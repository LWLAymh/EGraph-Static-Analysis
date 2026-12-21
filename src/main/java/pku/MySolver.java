package pku;

import java.math.BigInteger;
import java.util.TreeMap;
import java.util.Map;
import java.util.HashMap;
import java.util.TreeSet;
import java.util.List;
import java.util.ArrayList;
import java.util.Queue;
import java.util.ArrayDeque;
import java.util.Optional;
import java.util.Set;
import java.util.HashSet;
import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.*;
import pascal.taie.ir.stmt.*;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.ByteType;
import pascal.taie.language.type.ShortType;
import pascal.taie.language.type.CharType;

// 阅读路线：先看文件末尾 solve()，再看 CombinedAnalysis.solve() 和 step_joint()。
// 所有输入使用同一种 JointState，纯整数程序只是不使用其中的堆分量。
// 分析器沿 IR 控制流传播可能值，反复合流直到 worklist 为空，不是在执行被测程序。
// Java 提示：var 是编译时类型推断；record 可类比带自动 equals/hashCode 的只读数据结构。
public final class MySolver {
    // 符号是位集合：1 代表零，2 代表负，4 代表正；按位或表示可能性并集。
    // 例如 3=负或零，5=正或零，7=任意整数。编码 0 是底，不是具体整数零。
    private Boolean canP(int typ){
        return ((typ&4)!=0);
    }
    private Boolean canN(int typ){
        return ((typ&2)!=0);
    }
    private Boolean canZ(int typ){
        return ((typ&1)!=0);
    }
    // 以下两个函数返回符号原子的排序代表：负=-2、零=1、正=4。
    // 这些值用于比较符号类别及删除位，不是程序变量实际可能达到的最大/最小整数。
    private Integer max_can(int typ){
        if(canP(typ))return 4;
        if(canZ(typ))return 1;
        if(canN(typ))return -2;
        return 4;
    }
    private Integer min_can(int typ){
        if(canN(typ))return -2;
        if(canZ(typ))return 1;
        if(canP(typ))return 4;
        return -2;
    }
    // 只在输出时转换：实验输出域没有正或负这一项，所以内部 6 转为顶。
    // 底 0 在这里也保守打印顶；内部筛选时仍必须区分底与具体零（编码 1）。
    private String Set2Str(int typ){//0:1; -:2; +:4
        if(typ==0)return "+-0";
        if(typ==6)return "+-0";
        String ans="";
        if(typ<0)return ans;
        if(canP(typ))ans=ans+"+";
        if(canN(typ))ans=ans+"-";
        if(canZ(typ))ans=ans+"0";
        return ans;
    }
    private Integer MyAbs(int typ){
        if(typ<0)return -typ;
        return typ;
    }
    private Integer DelSet(int typ, int del){
        return (typ&(~del));
    }
    private Integer Num2Set(int v){
        if(v>0)return 4;
        if(v<0)return 2;
        if(v==0)return 1;
        return 0;
    }
    private Integer NegSet(int typ){
        Integer ans=0;
        if(canP(typ))ans=ans|2;
        if(canN(typ))ans=ans|4;
        if(canZ(typ))ans=ans|1;
        return ans;
    }
    // 这些算术函数接收抽象符号集合；正数加负数无法确定大小，结果包含三种符号。
    private Integer AddSet(int typx,int typy){
        if(typx==0||typy==0)return 0;
        if(canP(typx)&&canN(typy))return 7;
        if(canP(typy)&&canN(typx))return 7;
        int ans=0;
        if(canZ(typx)&&canZ(typy))ans|=1;
        if(canN(typx)||canN(typy))ans|=2;
        if(canP(typx)||canP(typy))ans|=4;
        return ans;
    }
    private Integer SubSet(int typx,int typy){
        return AddSet(typx,NegSet(typy));
    }
    private Integer MulSet(int typx,int typy){
        if(typx==0||typy==0)return 0;
        int ans=0;
        if(canZ(typx)||canZ(typy))ans|=1;
        if(canN(typx)&&canN(typy))ans|=4;
        if(canP(typx)&&canP(typy))ans|=4;
        if(canN(typx)&&canP(typy))ans|=2;
        if(canP(typx)&&canN(typy))ans|=2;
        return ans;
    }
    // Java 整数除法向零截断，例如 -3/2=-1、1/2=0，因此非零被除数也可能得到零。
    // 联合 arithmetic 会剔除除数的零位，再调用这里计算正常值的符号。
    private Integer DivSet(int typx,int typy){
        if(typx==0||typy==0)return 0;
        if(canZ(typy))return 0;
        int ans=0;
        if(canZ(typx))ans|=1;
        if(canN(typx)&&canN(typy))ans|=5;
        if(canP(typx)&&canP(typy))ans|=5;
        if(canN(typx)&&canP(typy))ans|=3;
        if(canP(typx)&&canN(typy))ans|=3;
        return ans;
    }
    private Integer RemSet(int typx,int typy){
        if(typx==0||typy==0)return 0;
        if(canZ(typy))return 0;
        return (typx|1);
    }
    // 返回 true 表示当前一对符号类别与指定真假边不相容，可以继续尝试删除端点。
    // 同为正数或同为负数不能确定大小关系，不能仅凭类别相同就排除比较。
    private Boolean cond_check(int valx, ConditionExp.Op op, int valy, Boolean flag){
        Boolean ans = false;
        return switch (op){
            case EQ -> (flag^(valx == valy));
            case NE -> (flag^(valx != valy));
            case LT -> (flag^(valx <  valy)) && (!((valx == valy) && valx!=1));
            case LE -> (flag^(valx <= valy)) && (!((valx == valy) && valx!=1));
            case GT -> (flag^(valx >  valy)) && (!((valx == valy) && valx!=1));
            case GE -> (flag^(valx >= valy)) && (!((valx == valy) && valx!=1));
        };
    }
    // 只是一次条件筛选的两个返回值，不是程序状态；record 自动生成 left()/right()。
    private record SignPair(int left, int right) {}

    // left/right 是变量编号，l/r 是符号掩码；flag=true 算真边，false 算假边。
    // Optional.empty() 表示该边不可达；成功时两个操作数都可能被收紧。
    private Optional<SignPair> select_cond(int left, int right, ConditionExp.Op op, boolean flag, int l, int r){
        // 同一 Var 的两个操作数相关，不能当成两个独立整数集合比较。
        if(left == right){
            if(l==0)return Optional.empty();
            Boolean t=switch (op){
                case EQ -> true;
                case NE -> false;
                case LT -> false;
                case LE -> true;
                case GT -> false;
                case GE -> true;
            };
            if(t^flag)return Optional.empty();
            else return Optional.of(new SignPair(l, l));
        }
        if((op == ConditionExp.Op.EQ && (flag))||(op == ConditionExp.Op.NE && (!flag))){
            l = l & r;
            r = l;
        }
        else if((op == ConditionExp.Op.EQ && (!flag))||(op == ConditionExp.Op.NE && (flag))){
            if(l == 1){
                r=DelSet(r,1);
            }
            else if(r == 1){
                l=DelSet(l,1);
            }
        }
        else {
            // 先从高端剔除与当前真假条件不相容的符号类别。
            while((l!=0)&&(r!=0)&&cond_check(max_can(l),op,max_can(r),flag)){
                int t=0;
                switch (op){
                    case EQ -> {t=0;}
                    case NE -> {t=0;}
                    case LT -> {t=1;}
                    case LE -> {t=1;}
                    case GT -> {t=2;}
                    case GE -> {t=2;}
                }
                if(t==0)break;
                if(t==1&&flag)l=DelSet(l,MyAbs(max_can(l)));
                else if(t==2&&(!flag))l=DelSet(l,MyAbs(max_can(l)));
                else r=DelSet(r,MyAbs(max_can(r)));
            }
            // 再检查低端；每次只删除符号位，不枚举具体整数。
            while((l!=0)&&(r!=0)&&cond_check(min_can(l),op,min_can(r),flag)){
                int t=0;
                switch (op){
                    case EQ -> {t=0;}
                    case NE -> {t=0;}
                    case LT -> {t=2;}
                    case LE -> {t=2;}
                    case GT -> {t=1;}
                    case GE -> {t=1;}
                }
                if(t==0)break;
                if(t==1&&flag)l=DelSet(l,MyAbs(min_can(l)));
                else if(t==2&&(!flag))l=DelSet(l,MyAbs(min_can(l)));
                else r=DelSet(r,MyAbs(min_can(r)));
            }
        }
        if(l==0||r==0)return Optional.empty();
        return Optional.of(new SignPair(l, r));
    }
    private static final int CALL_DEPTH = 3;
    // 小循环的前几轮按访问次数分开分析。
    private record Visit(int header, int exit, int count) {}

    // 一个方法上下文：最近三个调用语句。用 Invoke 对象区分不同方法中的同号语句。
    // 这是 Map 的键：同一方法由不同调用历史到达时，形参和局部变量可分开分析。
    // 调用历史从旧到新排列，call_context 负责保留最后三项；record 本身不自动截断。
    record MethodContext(JMethod method, List<Invoke> calls, LoopHint.Partition partition,
            List<Visit> visits) {
        MethodContext(JMethod method, List<Invoke> calls, LoopHint.Partition partition) {
            this(method, calls, partition, List.of());
        }

        MethodContext {
            // Map 的键不能在插入后改变，因此保存不可修改的列表。
            calls = List.copyOf(calls);
            visits = List.copyOf(visits);
        }
    }

    // worklist 中的一个节点 = 方法 + 上下文 + 方法内语句编号。
    // 队列只存待处理的位置，输入状态放在 JointMethod.inputs 中；出队时读取最新合流结果。
    record AnalysisNode(MethodContext context, int stmtIndex) {}

    // 联合值同时携带整数符号、引用对象集合及 null 的可能性。
    // sign 是整数可能符号，refs 是抽象对象编号集合，nullable 表示可能为 null。
    // term 是整数值的等价类句柄，null 表示没有等式证明。引用不使用 term。
    // original 保留条件压缩前的表达式。若 a == 2 的真边上 a 被收窄成 2，
    // a 仍然等于原来的表达式。合流后可以据此找回两条路径都成立的等式。
    private record JointValue(int sign, Set<Integer> refs, boolean nullable,
            IntEGraph.Id term, IntEGraph.Id original, IntRange range) {
        JointValue(int sign, Set<Integer> refs, boolean nullable) {
            this(sign, refs, nullable, null, null, IntRange.forSign(sign));
        }

        JointValue also(IntEGraph.Id other) {
            if (other == null || sign == 0 || IntEGraph.same(term, other)) return this;
            return new JointValue(sign, refs, nullable, term, other, range);
        }

        IntEGraph.Id alternate() {
            return original == null ? term : original;
        }

        JointValue narrowedFrom(JointValue before) {
            var base = before.original != null ? before.original : before.term;
            if (sign == 0 || base == null || IntEGraph.same(base, term)) return this;
            return also(base);
        }

        private boolean knows(IntEGraph.Id id) {
            return IntEGraph.same(term, id) || IntEGraph.same(original, id);
        }

        BigInteger exactConstant() {
            if (term != null && term.exactConstant() != null) return term.exactConstant();
            return range.lo() == range.hi() ? BigInteger.valueOf(range.lo()) : null;
        }

        // switch 标签和循环计数器只接受 int。不能把数学整数的高位截掉再匹配。
        Integer constant() {
            var n = exactConstant();
            return n != null && n.bitLength() < Integer.SIZE ? n.intValue() : null;
        }

        private static final JointValue BOTTOM = new JointValue(0, Set.of(), false);
        private static final JointValue NULL = new JointValue(0, Set.of(), true);

        JointValue {
            refs = Set.copyOf(refs);
        }

        // 返回新值：sign 按位或、refs 集合并、nullable 逻辑或，旧 JointValue 不会被改动。
        JointValue join(JointValue other) {
            if (equals(BOTTOM)) return other;
            if (other.equals(BOTTOM)) return this;
            var objects = new HashSet<>(refs);
            objects.addAll(other.refs);
            // sign 是可能性，取并集。term 是必然相等的证明，只保留各路径共有的事实。
            // 例如循环头第一次 i=0，回边 i=1，第二次合流就会丢弃这个常量。
            var common = other.knows(term) ? term : null;
            var base = other.knows(original) ? original : null;
            return new JointValue(sign | other.sign, objects, nullable || other.nullable,
                    common != null ? common : base, common != null ? base : null, range.join(other.range));
        }
    }

    // path 区分多维数组隐式分配的子数组；调用历史区分工厂方法产生的对象。
    // New 自带所属方法身份，不同方法相同语句编号不会撞在一起。
    // 同一分配位置可按有限调用历史细分对象；输出时才换成 Benchmark.alloc 标号。
    private record JointHeap(New allocation, List<Invoke> calls, String path, LoopHint.Partition partition) {}

    // object=-1 表示静态字段；field=null 表示数组的 zero/rest 元素位置。
    // 例如 (h,p,-1) 是对象字段，(-1,C.n,-1) 是静态字段，(h,null,0/1) 是数组槽。
    // 不同别名只要定位到同一 HeapCell，就读写 memory 中同一个位置。
    private record HeapCell(int object, JField field, int slot) {}

    // 唯一分析引擎；非 static 内部类可以直接调用外层的符号算术、条件辅助函数。
    // 对象编号/类型/输出标号表属于整次分析；每条语句的值快照放在 JointState。
    private final class CombinedAnalysis {
        // 负编号留给分析入口已有的堆对象，-1 仍表示静态字段。
        private static final int ARG_ARRAY = -2;
        private static final int ARG_STRING = -3;
        private static final int CLASS_OBJECT = -4;
        // 关闭等式引擎时，基线仍保留整数区间与小循环分区。
        private final boolean useGraph = Boolean.parseBoolean(System.getProperty("pku.egraph", "true"));
        private final IntEGraph graph = new IntEGraph();
        private Map<Integer, LoopHint> loops = Map.of();
        private Map<JMethod, FunctionContract> contracts = Map.of();
        private final Map<Integer, String> skippedContracts = new TreeMap<>();

        // 有界地分开小循环的前几次迭代。若把 i 和 x 都在第一次回边就合流，
        // i < 4 无法阻止 x++ 的区间一直扩大到 int 上界，最终误报可能溢出。
        // 计数达到上限后继续合流、迭代到不动点，不丢弃任何回边。
        private static final int MAX_VISITS = 8;
        private static final int MAX_NESTING = 2;
        private final Map<Integer, If> headers = new HashMap<>();

        private void indexLoops(IR ir) {
            for (Stmt stmt : ir) {
                int t = LoopHint.target(stmt);
                if (t >= 0 && t < stmt.getIndex() && ir.getStmt(t) instanceof If guard
                        && LoopHint.target(guard) > stmt.getIndex()) {
                    headers.put(t, guard);
                }
            }
        }

        private boolean small(JointValue value) {
            return value.sign() != 0 && value.range().lo() >= -MAX_VISITS
                    && value.range().hi() <= MAX_VISITS;
        }

        private List<Visit> visits(List<Visit> active, int index, JointState state, LoopHint hint) {
            var guard = headers.get(index);
            if (active.isEmpty() && guard == null) return active;
            var result = new ArrayList<Visit>(active.size() + 1);
            int count = 0;
            for (var visit : active) {
                if (visit.header() == index) count = visit.count() + 1;
                else if (visit.header() < index && index < visit.exit()) result.add(visit);
            }
            // 用户或推断得到的有限集合沿用原先的分区，它还会区分堆对象。
            if (guard != null && result.size() < MAX_NESTING && (hint == null || hint.counter == null)) {
                var cond = guard.getCondition();
                if (count > 0 || small(value(state, cond.getOperand1()))
                        && small(value(state, cond.getOperand2()))) {
                    result.add(new Visit(index, LoopHint.target(guard), Math.min(count, MAX_VISITS)));
                }
            }
            return result;
        }

        // 分区只用于区分状态，计数器未知或超出候选集合时仍会传播这条路径。
        private MethodContext partition(MethodContext context, int index, JointState state) {
            if (context.method() != World.get().getMainMethod()) return context;
            var key = context.partition();
            if (key != null && (index < key.header() || index >= loops.get(key.header()).exit)) {
                key = null;
            }
            var hint = loops.get(index);
            if (hint != null && hint.counter != null) {
                Integer n = value(state, hint.counter).constant();
                key = n != null && hint.values.contains(n) ? new LoopHint.Partition(index, n) : null;
            }
            var path = visits(context.visits(), index, state, hint);
            return java.util.Objects.equals(key, context.partition()) && path.equals(context.visits()) ? context
                    : new MethodContext(context.method(), context.calls(), key, path);
        }

        // 抽象调用上下文可能代表许多次动态执行。截断过的调用链、循环内的
        // 调用点都无法保证是唯一一次调用，此时不能把它们的值命名为同一个 S。
        private final Map<Invoke, Boolean> singleCallSites = new HashMap<>();

        private boolean singleInvocation(List<Invoke> calls) {
            if (calls.size() >= CALL_DEPTH) return false;
            for (var call : calls) {
                if (!singleCallSites.computeIfAbsent(call, site -> {
                    var ir = site.getContainer().getIR();
                    if (!ir.getExceptionEntries().isEmpty()) return false;
                    for (Stmt stmt : ir) {
                        if (stmt.getIndex() < site.getIndex()) continue;
                        if (stmt instanceof SwitchStmt) return false;
                        int target = LoopHint.target(stmt);
                        if (target >= 0 && target <= site.getIndex()) return false;
                    }
                    return true;
                })) return false;
            }
            return true;
        }

        // The guard's exit edge still has the loop-head values. A break can
        // follow mutations and reaches the same successor without this binding.
        private void bindExit(AnalysisNode node, JointState out) {
            if (node.context().method() != World.get().getMainMethod()) return;
            LoopHint hint = loops.get(node.stmtIndex());
            var calls = node.context().calls();
            if (hint == null || hint.equations.isEmpty() || !singleInvocation(calls)) return;
            LoopHint.Exit exit;
            try {
                exit = hint.exit(graph, calls);
            } catch (IllegalArgumentException budget) {
                // 新上下文可能再也装不下独立的出口项，保留原始工作列表结果。
                return;
            }
            var projected = hint.exitTerms(exit, graph, v -> value(out, v).term());
            for (var item : projected.entrySet()) {
                Var variable = item.getKey();
                JointValue old = value(out, variable);
                if (old.sign() == 0) continue;
                var basis = exit.visible().get(variable);
                var term = item.getValue();
                // 即使循环内写过 n，n++ 后再 n-- 也可能已恢复原表达式。
                // 当前状态已有有效项时，不能只因为语法上写过就用新符号替换它。
                if (old.term() != null && (!hint.isModified(variable)
                        || (IntEGraph.same(term, basis) && basis.exactConstant() == null))) {
                    out.locals.put(variable.getIndex(), old.also(basis));
                    continue;
                }
                var next = number(old.sign(), term, old.range()).also(basis);
                out.locals.put(variable.getIndex(), next);
            }
        }
        private final Map<JointHeap, Integer> heaps = new HashMap<>();
        private final Map<Integer, Type> heapTypes = new HashMap<>();
        private final Map<Integer, Integer> heapLengths = new HashMap<>();
        private final Map<Integer, Integer> labels = new HashMap<>();
        private final Map<New, Integer> allocationLabels = new HashMap<>();
        // 每个方法上下文有独立的输入表；queued 只记录排队资格，不保存状态副本。
        private final Map<MethodContext, JointMethod> methods = new HashMap<>();
        private final Queue<AnalysisNode> worklist = new ArrayDeque<>();
        private final Set<AnalysisNode> queued = new HashSet<>();

        // 一个程序位置的抽象快照：locals 属于当前方法，memory 描述当前路径可见的堆。
        // locals 缺键是底；已分配对象的未写字段则通过 default_value 得到零或 null。
        private final class JointState {
            // 局部编号只在本方法内唯一，跨调用时必须重新按形参编号绑定。
            final Map<Integer, JointValue> locals = new HashMap<>();
            // 记录局部快照来自哪个唯一堆单元，字段未改写时可反向筛选。
            // 这是当前值与堆单元等值的证明；删除来源不会删除已经读到的旧值。
            final Map<Integer, HeapCell> origins = new HashMap<>();
            final Map<HeapCell, JointValue> memory = new HashMap<>();
            final Set<Integer> allocated = new HashSet<>();
            // 一个编号可能汇总多个对象时，后续写入必须保守保留旧的可能值。
            final Set<Integer> repeated = new HashSet<>();
            final Set<JClass> initialized = new HashSet<>();
            final Set<JClass> mayInitialize = new HashSet<>();

            void applyEffects(JointState exit) {
                origins.clear();
                memory.putAll(exit.memory);
                allocated.addAll(exit.allocated);
                repeated.addAll(exit.repeated);
                initialized.addAll(exit.initialized);
                mayInitialize.addAll(exit.mayInitialize);
            }

            // 复制 Map/Set 容器，后继修改副本不改动前驱或其他分支；不可变 JointValue 可以共享。
            // 所以这里不是对整个 Java 对象图递归深拷贝。
            JointState copy() {
                var out = new JointState();
                out.locals.putAll(locals);
                out.origins.putAll(origins);
                out.memory.putAll(memory);
                out.allocated.addAll(allocated);
                out.repeated.addAll(repeated);
                out.initialized.addAll(initialized);
                out.mayInitialize.addAll(mayInitialize);
                return out;
            }

            // 未分配对象读为底；静态字段 object=-1 不需要实例分配。
            // 对象已经存在但没有显式写入记录时，才使用 Java 默认值。
            JointValue read(HeapCell cell) {
                if (cell.object() >= 0 && !allocated.contains(cell.object())) {
                    return JointValue.BOTTOM;
                }
                return memory.getOrDefault(cell, default_value(cell));
            }

            // 把另一条路径合并进当前位置；返回值决定是否重新处理当前节点。
            // 值取并集；来源证明 origins 则只保留两条路径都认可的关系。
            boolean merge(JointState other) {
                // 第 1 步：把 other 的信息合入当前对象 this，本函数会原地修改 this。
                // changed 记录是否真的增加了可能值或失去了来源证明；返回 false 就不用重新分析该节点。
                boolean changed = false;
                // 第 2 步：按局部变量编号合流。只遍历 other 的键即可，other 缺键相当于底，不会扩充旧值。
                for (var entry : other.locals.entrySet()) {
                    // 例如当前 x 是正数，另一条路径 x 是零，join 后 x 就是正数或零；不是用新值覆盖旧值。
                    JointValue old = locals.getOrDefault(entry.getKey(), JointValue.BOTTOM);
                    JointValue merged = old.join(entry.getValue());
                    // JointValue 是 record，equals 比较各分量的值；相同的抽象结果不会触发无意义的重算。
                    if (!merged.equals(old)) {
                        locals.put(entry.getKey(), merged);
                        changed = true;
                    }
                }
                // 遍历键的副本，允许删除原 Map 中失效的来源，避免并发修改异常。
                // 第 3 步：来源证明要求所有前驱都成立。例如只有一条路径上 x 等于 obj.f，就不能在合流后继续这样认为。
                for (int id : new HashSet<>(origins.keySet())) {
                    if (!origins.get(id).equals(other.origins.get(id))) {
                        origins.remove(id);
                        changed = true;
                    }
                }
                // 对双方显式单元的并集读取；read 会按各自分配状态补默认值。
                // 第 4 步：对两边出现过的每个堆单元合流。即使一边没有显式记录，也要通过 read 补它自己的默认值或底。
                var cells = new HashSet<>(memory.keySet());
                cells.addAll(other.memory.keySet());
                for (var cell : cells) {
                    // 此时两边的 allocated 仍各自独立：对象尚未存在的那条路径读为底，不能凭空贡献整数零。
                    JointValue old = read(cell);
                    JointValue merged = old.join(other.read(cell));
                    if (!merged.equals(old)) {
                        memory.put(cell, merged);
                        changed = true;
                    }
                }
                // 必须先算双方堆值再合并 allocated，不能让旧状态误以为新对象此前已存在。
                // 第 5 步：最后合并对象存在性与汇总标记。|= 会执行右侧 addAll；即使 changed 已为 true，也不能漏合并集合。
                changed |= allocated.addAll(other.allocated);
                changed |= repeated.addAll(other.repeated);
                changed |= initialized.retainAll(other.initialized);
                changed |= mayInitialize.addAll(other.mayInitialize);
                // 第 6 步：把变化标志交给 propagate 或 return_joint，决定是否唤醒后继或调用者。
                return changed;
            }
        }

        // 一个方法上下文的分析容器；inputs 中每条语句仍有独立的 JointState。
        // exit==null 表示尚未发现正常返回；void 已返回时 returned 也可能是底，但 exit 非空。
        private final class JointMethod {
            final IR ir;
            final Map<Integer, JointState> inputs = new HashMap<>();
            // 历史被截断后不能靠弹出一项找调用者，必须显式保存返回依赖。
            final Set<AnalysisNode> callers = new HashSet<>();
            JointState exit;
            JointValue returned = JointValue.BOTTOM;

            JointMethod(IR ir) {
                this.ir = ir;
            }
        }

        // main 的 args 是真实的非空数组。参数元素可能为空，也可能是任意字符串。
        // 数组本身有唯一身份，未知字符串以一个摘要对象保守表示。
        private JointState entryState(IR ir) {
            var entry = new JointState();
            var args = ir.getParam(0);
            var type = (ArrayType) args.getType();
            heapTypes.put(ARG_ARRAY, type);
            heapTypes.put(ARG_STRING, type.elementType());
            entry.locals.put(args.getIndex(), new JointValue(0, Set.of(ARG_ARRAY), false));
            entry.repeated.add(ARG_STRING);
            entry.repeated.add(CLASS_OBJECT);
            var element = new JointValue(0, Set.of(ARG_STRING), true);
            entry.memory.put(new HeapCell(ARG_ARRAY, null, 0), element);
            entry.memory.put(new HeapCell(ARG_ARRAY, null, 1), element);
            return entry;
        }

        private JointValue default_value(HeapCell cell) {
            Type type = cell.field() != null ? cell.field().getType()
                    : ((ArrayType) heapTypes.get(cell.object())).elementType();
            return type instanceof ReferenceType ? JointValue.NULL : integer(0);
        }

        // 字符串和类字面量都是非空对象。按运行时类型汇总，不能当作 null。
        private JointValue literalValue(Literal literal) {
            if (literal instanceof IntLiteral i) return integer(i.getValue());
            if (literal instanceof NullLiteral) return JointValue.NULL;
            if (literal instanceof StringLiteral || literal instanceof ClassLiteral) {
                int id = literal instanceof StringLiteral ? ARG_STRING : CLASS_OBJECT;
                heapTypes.put(id, literal.getType());
                return new JointValue(0, Set.of(id), false);
            }
            return new JointValue(7, Set.of(), false);
        }

        // 先查 Var 自带的常量元数据，再查 locals；IR 常量实参同样由 Var 承载。
        // 只有 isConst() 为真才能调用 getConstValue()，普通局部变量不一定带常量元数据。
        private JointValue value(JointState state, Var var) {
            if (var.isConst()) return literalValue(var.getConstValue());
            return state.locals.getOrDefault(var.getIndex(), JointValue.BOTTOM);
        }

        // computeIfAbsent 有键就返回旧容器，没有才运行 lambda 创建容器。
        // 这里的 lambda 只是对象工厂，不是递归执行的函数摘要。
        private JointMethod method(MethodContext context) {
            return methods.computeIfAbsent(context,
                    key -> new JointMethod(key.method().getIR()));
        }

        // Set.add 返回 true 表示节点此前不在队列中；只有这时才实际 offer，避免重复排队。
        private void schedule(AnalysisNode node) {
            if (queued.add(node)) {
                worklist.offer(node);
            }
        }

        // 正常控制流边统一在这里合流、调度，不递归执行后继。
        // 首次到达即使是空状态也要入队，例如 main、无参方法和纯整数程序。
        private void propagate(MethodContext context, int index, JointState state) {
            context = partition(context, index, state);
            // 第 1 步：找到“目标方法 + 最近三次调用位置”对应的容器；不同上下文的语句输入表互相独立。
            JointMethod data = method(context);
            // 第 2 步：过滤越界后继。index 是该方法 IR 中的语句下标，不是 Java 源码行号。
            if (index < 0 || index >= data.ir.getStmts().size()) {
                return;
            }
            // 第 3 步：取这个目标位置累计收到的输入。null 表示从未到达，与一个已到达但各 Map 为空的状态不同。
            JointState old = data.inputs.get(index);
            // 首次输入保存副本；后续输入合流，实际变化才重新入队。
            if (old == null) {
                // 首次到达：保存容器副本，避免以后修改目标输入时顺便改动传入的 state。
                // 只要发现可达，就必须处理一次该语句，哪怕当前没有任何局部变量。
                data.inputs.put(index, state.copy());
                schedule(new AnalysisNode(context, index));
            // 后续到达：把新路径合入已存输入；只有合流结果变化才入队。
            // 队列里只存节点身份，处理时会读取最新输入，因此多次合流可以共用一次待处理任务。
            } else if (old.merge(state)) {
                schedule(new AnalysisNode(context, index));
            }
        }

        // 追加当前调用位置、保留最近三项，并绑定实际目标方法；有限历史使递归上下文数量有限。
        private MethodContext call_context(MethodContext caller, Invoke call, JMethod target) {
            var history = new ArrayList<>(caller.calls());
            history.add(call);
            if (history.size() > CALL_DEPTH) {
                history.remove(0);
            }
            return new MethodContext(target, history, caller.partition());
        }

        // 按分配位置、调用历史、数组子路径取得稳定编号；heaps.size() 只在首次创建时使用。
        // 内部 heapId 可以为 0，与 alloc 的正整数输出标号不是同一套编号。
        private int heap(New allocation, MethodContext context, String path, Type type) {
            var key = new JointHeap(allocation, context.calls(), path, context.partition());
            int id = heaps.computeIfAbsent(key, unused -> heaps.size());
            heapTypes.put(id, type);
            if (path.isEmpty() && allocationLabels.containsKey(allocation)) {
                labels.put(id, allocationLabels.get(allocation));
            }
            return id;
        }

        // 只识别 IR 明确携带的常量长度；-1 表示未知，不是合法数组长度。
        private int exact_length(Var length) {
            return length.isConst() && length.getConstValue() instanceof IntLiteral number
                    ? number.getValue() : -1;
        }

        // 同一编号再次分配时可能代表多个具体对象：保留旧值，并加入新对象默认值。
        // 先使该对象的读取来源失效，避免用分配前的快照收紧分配后的字段。
        private void initialize(JointState state, int object) {
            state.origins.values().removeIf(cell -> cell.object() == object);
            if (!state.allocated.add(object)) {
                state.repeated.add(object);
                // 同一抽象对象可能代表多次分配，保留旧对象并加入新对象的默认值。
                for (var cell : new ArrayList<>(state.memory.keySet())) {
                    if (cell.object() == object) {
                        state.memory.put(cell, state.memory.get(cell).join(default_value(cell)));
                    }
                }
            }
        }

        // NewMultiArray 一次产生多层数组；这里递归深度由有限维数决定，不是被测方法的递归。
        // 每层按 zero/rest 建立隐式子数组，直到最后一层实际分配的维度。
        private void initialize_array(New allocation, MethodContext context, JointState state,
                int object, ArrayType type, List<Var> lengths, int depth, String path) {
            heapLengths.put(object, exact_length(lengths.get(depth)));
            if (depth + 1 >= lengths.size()) {
                return;
            }
            ArrayType childType = (ArrayType) type.elementType();
            for (int slot = 0; slot < 2; slot++) {
                int length = heapLengths.get(object);
                // 长度 0 无元素；长度 1 不存在正下标，所以跳过对应子数组。
                if (length == 0 || (slot == 1 && length == 1)) {
                    continue;
                }
                String childPath = path + "/" + slot;
                int child = heap(allocation, context, childPath, childType);
                initialize(state, child);
                // 未知长度或长度大于 2 的 rest 可能汇总多个具体子数组。
                if (slot == 1 && (length < 0 || length > 2)) {
                    state.repeated.add(child);
                }
                var cell = new HeapCell(object, null, slot);
                JointValue ref = new JointValue(0, Set.of(child), false);
                state.memory.put(cell, state.repeated.contains(object)
                        ? state.read(cell).join(ref) : ref);
                initialize_array(allocation, context, state, child, childType,
                        lengths, depth + 1, childPath);
            }
        }

        // 解析完整 JField，再根据 base 引用集合展开实例字段；静态字段使用全局 object=-1。
        // 若 x 指向 h1/h2，则 x.n 对应 (h1,n) 和 (h2,n) 两个候选单元。
        private Set<HeapCell> field_cells(JointState state, FieldAccess access) {
            JField field = access.getFieldRef().resolve();
            Set<HeapCell> cells = new HashSet<>();
            if (access instanceof InstanceFieldAccess instance) {
                for (int object : value(state, instance.getBase()).refs()) {
                    cells.add(new HeapCell(object, field, -1));
                }
            } else {
                cells.add(new HeapCell(-1, field, -1));
            }
            return cells;
        }

        // 下标零位选 zero 槽、正位选 rest 槽；含 +0 则同时访问两个槽。
        // 实验正常访问无负下标；同一数组不同分区仍共享该数组的对象编号。
        private Set<HeapCell> array_cells(JointState state, ArrayAccess access) {
            int sign = value(state, access.getIndex()).sign();
            Set<HeapCell> cells = new HashSet<>();
            for (int object : value(state, access.getBase()).refs()) {
                if ((sign & 1) != 0) {
                    cells.add(new HeapCell(object, null, 0));
                }
                if ((sign & 4) != 0) {
                    cells.add(new HeapCell(object, null, 1));
                }
            }
            return cells;
        }

        // 通过多个别名读取时要合并所有候选单元的值，不能只拿第一个对象。
        private JointValue read_cells(JointState state, Set<HeapCell> cells) {
            JointValue result = JointValue.BOTTOM;
            for (var cell : cells) {
                result = result.join(state.read(cell));
            }
            return result;
        }

        // 强更新直接替换；弱更新把旧值和新值取并集。
        // 候选单元唯一且未标记汇总时才能尝试强更新；rest 槽还要求已知长度恰为 2。
        private void write_cells(JointState state, Set<HeapCell> cells, JointValue value) {
            for (var cell : cells) {
                // 写入使旧快照来源失效，但旧局部值保留，因此晚写不会追溯污染早读。
                state.origins.values().removeIf(cell::equals);
                boolean strong = cells.size() == 1 && !state.repeated.contains(cell.object());
                if (cell.field() == null && cell.slot() == 1) {
                    int length = heapLengths.getOrDefault(cell.object(), -1);
                    strong &= length == 2;
                }
                state.memory.put(cell, strong ? value : state.read(cell).join(value));
            }
        }

        private JointValue integer(int n) {
            return new JointValue(Num2Set(n), Set.of(), false,
                    useGraph ? graph.literal(n) : null, null, IntRange.point(n));
        }

        private JointValue integer(BigInteger n) {
            if (n.bitLength() < Integer.SIZE) return integer(n.intValue());
            return new JointValue(Num2Set(n.signum()), Set.of(), false,
                    useGraph ? graph.literal(n) : null, null, IntRange.point(n));
        }

        private JointValue number(int sign, IntEGraph.Id term, IntRange range) {
            if (sign == 0) return JointValue.BOTTOM;
            if (term != null && term.exactConstant() != null) return integer(term.exactConstant());
            if (IntEGraph.same(term, graph.inputLength)) sign &= 5;
            sign &= range.signs();
            if (sign == 0) return JointValue.BOTTOM;
            range = range.intersect(IntRange.forSign(sign));
            if (range.lo() == range.hi()) {
                // 保留从循环不变量得到的表达式。当前迭代的单点值在后续合流中可能扩大。
                return integer(BigInteger.valueOf(range.lo())).also(term);
            }
            return new JointValue(sign, Set.of(), false, term, null, range);
        }

        // 原项和投影项在当前路径上都有效，但不能把它们 union 到全局图。
        // 对两套表示分别做同一个运算，避免用局部等式污染其他路径。
        private JointValue compute(IntEGraph.Op op, JointValue a, JointValue b, boolean sameRead) {
            int left = a.sign(), right = b.sign();
            int sign = switch (op) {
                case ADD -> AddSet(left, right);
                case SUB -> SubSet(left, right);
                case MUL -> MulSet(left, right);
                case DIV -> DivSet(left, right & 6);
                case REM -> RemSet(left, right & 6);
            };
            if (sign == 0) return JointValue.BOTTOM;
            IntRange range = a.range().apply(op, b.range());
            if (!IntEGraph.OVERFLOW && op == IntEGraph.Op.MUL
                    && (sameRead || IntEGraph.same(a.term(), b.term()))) {
                // 两个因子是同一个值。数学整数的平方非负，Java int 的平方可能回绕为负。
                sign &= 5;
            }
            if (range == null) {
                sign = 7; // 模 2^32 回绕可能使符号翻转，交给等式引擎进一步化简。
                range = IntRange.ANY;
            } else if (range.lo() == range.hi()) {
                sign = range.signs();
            }
            if (!useGraph || ((op == IntEGraph.Op.DIV || op == IntEGraph.Op.REM) && canZ(right))) {
                return number(sign, null, range);
            }
            var term = graph.apply(op, a.term(), b.term(), sameRead);
            if (a.original() == null && b.original() == null) {
                if (IntEGraph.same(term, a.term())) return a;
                if (IntEGraph.same(term, b.term())) return b;
                return number(sign, term, range);
            }
            // 即使当前路径上 0*0 的结果与某个操作数相同，也要同步构造
            // 备选项 x*x。下次迭代的 x 可能非零，合流仍需识别同一个表达式。
            var other = graph.apply(op, a.alternate(), b.alternate(), sameRead);
            // 两种等价表示若给出矛盾的常数，不能让备用值覆盖数值域的确定结果。
            var alternate = other == null ? null : other.exactConstant();
            if (alternate != null && (IntRange.point(alternate).intersect(range) == null
                    || (sign & Num2Set(alternate.signum())) == 0)) {
                return number(sign, term, range);
            }
            if (term == null || alternate != null) {
                return number(sign, other, range).also(term);
            }
            return number(sign, term, range).also(other);
        }

        private JointValue arithmetic(ArithmeticExp exp, JointState state) {
            Var x = exp.getOperand1(), y = exp.getOperand2();
            return compute(IntEGraph.Op.valueOf(exp.getOperator().name()),
                    value(state, x), value(state, y), x.equals(y));
        }

        private JointValue unary(UnaryExp exp, JointState in) {
            if (exp instanceof NegExp neg) {
                return compute(IntEGraph.Op.SUB, integer(0), value(in, neg.getOperand()), false);
            }
            if (exp instanceof ArrayLengthExp length) {
                Var base = length.getBase();
                if (useGraph && value(in, base).refs().equals(Set.of(ARG_ARRAY))) {
                    return number(5, graph.inputLength, IntRange.NONNEGATIVE);
                }
                return new JointValue(5, Set.of(), false);
            }
            return new JointValue(7, Set.of(), false);
        }

        private JointValue instanceOf(InstanceOfExp expr, JointState state) {
            var ref = value(state, expr.getValue());
            var types = World.get().getTypeSystem();
            // Java 的 null instanceof T 恒为 false。对于合流的引用逐个检查具体类型。
            int sign = ref.nullable() ? 1 : 0;
            for (int id : ref.refs()) {
                var type = heapTypes.get(id);
                if (type == null) sign |= 5;
                else sign |= types.isSubtype(expr.getCheckedType(), type) ? 4 : 1;
            }
            if (sign == 1 || sign == 4) return integer(sign == 1 ? 0 : 1);
            return number(5, null, new IntRange(0, 1));
        }

        private JointValue castValue(CastExp cast, JointValue value) {
            Type type = cast.getCastType();
            if (type instanceof ReferenceType || value.equals(JointValue.BOTTOM)) return value;
            Type source = cast.getValue().getType();
            if (type instanceof IntType && (source instanceof IntType || source instanceof ByteType
                    || source instanceof ShortType || source instanceof CharType)) {
                return value;
            }
            int low, high;
            if (type instanceof ByteType) {
                low = Byte.MIN_VALUE;
                high = Byte.MAX_VALUE;
            } else if (type instanceof ShortType) {
                low = Short.MIN_VALUE;
                high = Short.MAX_VALUE;
            } else if (type instanceof CharType) {
                low = Character.MIN_VALUE;
                high = Character.MAX_VALUE;
            } else {
                return new JointValue(7, Set.of(), false);
            }
            if (value.range().lo() >= low && value.range().hi() <= high) return value;
            var n = value.exactConstant();
            if (n != null) return integer(type instanceof ByteType ? (int) n.byteValue()
                    : type instanceof ShortType ? (int) n.shortValue() : (char) n.intValue());
            // 窄化转换可能截掉高位。即使原项已知，也不能沿用它的等价类。
            return number(7, null, new IntRange(low, high));
        }

        private JointState transfer_joint(MethodContext context, Stmt stmt, JointState in) {
            // 第 1 步：复制执行前状态，所有写入落到 out；读取操作数仍用 in，模拟一次赋值的先读后写。
            // 例如 x = -x，右侧要读旧 x，而不是刚写入的新 x。
            JointState out = in.copy();
            // 局部变量重定义先撤销旧来源；Copy/Load 分支随后按实际情况建立新来源。
            // 第 2 步：只要本条语句重新定义了局部变量，就先取消它过去与字段/数组单元的等值关系。
            // 这里 instanceof 后的 definition/assigned 是 Java 模式变量，匹配成功后可以直接调用对应类型的方法。
            if (stmt instanceof DefinitionStmt<?, ?> definition
                    && definition.getLValue() instanceof Var assigned) {
                out.origins.remove(assigned.getIndex());
            }
            // 第 3 步：按 IR 的具体语句类型处理。一条 stmt 只进入下面某一个分支。
            if (stmt instanceof AssignLiteral assign) {
                // 常量赋值，例如 x = -2：Num2Set 把具体整数变成符号位；引用常量 null 使用 JointValue.NULL。
                JointValue literal = literalValue(assign.getRValue());
                out.locals.put(assign.getLValue().getIndex(), literal);
            } else if (stmt instanceof Copy copy) {
                // 复制赋值，例如 y = x：复制的是 x 的抽象值，对象引用复制后仍可能指向同一个对象。
                out.locals.put(copy.getLValue().getIndex(), value(in, copy.getRValue()));
                // 若 x 仍与某个堆单元等值，y = x 后 y 也与它等值；没有来源就不建立这种证明。
                HeapCell origin = in.origins.get(copy.getRValue().getIndex());
                if (origin != null) {
                    out.origins.put(copy.getLValue().getIndex(), origin);
                }
            } else if (stmt instanceof InstanceOf test) {
                out.locals.put(test.getLValue().getIndex(), instanceOf(test.getRValue(), in));
            } else if (stmt instanceof Cast cast) {
                // 类型转换分支：当前模型沿用操作数的符号/引用信息，不在此细分转换后的取值。
                var exp = cast.getRValue();
                out.locals.put(cast.getLValue().getIndex(), castValue(exp, value(in, exp.getValue())));
            // new 给出身份和默认值；之后的构造器 Invoke 才执行字段初始化赋值。
            } else if (stmt instanceof New allocation) {
                // new 分支第 1 步：取分配表达式的类型，再按分配位置和调用上下文获取抽象对象编号。
                // 这个 object 是分析器分配的内部编号，不是 Benchmark.alloc 的输出标号，也不是 Java 内存地址。
                var exp = allocation.getRValue();
                int object = heap(allocation, context, "", exp.getType());
                // new 分支第 2 步：记录对象已经存在；如果同一抽象编号再次分配，标记为汇总对象并保守处理初始化。
                initialize(out, object);
                // new 分支第 3 步：左侧得到非 null 引用 {object}；sign=0 表示它不携带整数可能值。
                out.locals.put(allocation.getLValue().getIndex(),
                        new JointValue(0, Set.of(object), false));
                // new 分支第 4 步：多维数组还要建立隐式子数组；普通一维数组只额外记录可确定的长度。
                if (exp instanceof NewMultiArray array) {
                    initialize_array(allocation, context, out, object, array.getType(),
                            array.getLengths(), 0, "");
                } else if (exp instanceof NewArray array) {
                    heapLengths.put(object, exact_length(array.getLength()));
                }
            } else if (stmt instanceof Binary binary) {
                JointValue result = binary.getRValue() instanceof ArithmeticExp arithmetic
                        ? arithmetic(arithmetic, in) : new JointValue(7, Set.of(), false);
                out.locals.put(binary.getLValue().getIndex(), result);
            } else if (stmt instanceof Unary unary) {
                out.locals.put(unary.getLValue().getIndex(), unary(unary.getRValue(), in));
            // 这里保存本次读取的值快照；后续写字段不会直接改写这个局部值。
            } else if (stmt instanceof LoadField load) {
                // 读字段，例如 t = obj.f：先把 obj 可能指向的对象映射为各自的 f 单元；静态字段使用专用单元。
                Set<HeapCell> cells = field_cells(in, load.getFieldAccess());
                // 把所有候选单元的值取并集后写入 t；t 保存本次读取的快照，之后 obj.f 改写不会自动改 t。
                out.locals.put(load.getLValue().getIndex(), read_cells(in, cells));
                if (cells.size() == 1) {
                    // 只有候选单元恰好一个才记来源；后续条件筛选还会进一步检查它是否代表唯一具体位置。
                    out.origins.put(load.getLValue().getIndex(), cells.iterator().next());
                }
            } else if (stmt instanceof StoreField store) {
                // 写字段，例如 obj.f = x：右侧从 in 读取，堆写入 out；write_cells 决定强覆盖还是与旧值取并集。
                write_cells(out, field_cells(in, store.getFieldAccess()), value(in, store.getRValue()));
            } else if (stmt instanceof LoadArray load) {
                // 读数组，例如 t = a[i]：根据 a 的指向和 i 的符号，选择下标零分区或正下标分区。
                // 例如 i 可能为零或正数，就读取两个分区并合流；同样只在单个候选单元时保存来源。
                Set<HeapCell> cells = array_cells(in, load.getArrayAccess());
                out.locals.put(load.getLValue().getIndex(), read_cells(in, cells));
                if (cells.size() == 1) {
                    out.origins.put(load.getLValue().getIndex(), cells.iterator().next());
                }
            } else if (stmt instanceof StoreArray store) {
                // 写数组与字段写入共用 write_cells；正下标分区通常汇总多个元素，不能随意强覆盖。
                write_cells(out, array_cells(in, store.getArrayAccess()), value(in, store.getRValue()));
            }
            // 第 4 步：返回执行后快照。未匹配的普通语句保持副本不变；本函数不负责选择后继或入队。
            return out;
        }

        // if(x.n>0) 比较的是字段读取后的 IR 临时变量，后续再次读 x.n 也可以利用这个条件。
        // 仅当来源仍有效且单元足够唯一时反馈，不能把多个对象的联合读取都强改成同一个值。
        private void refine_origin(JointState state, Var var, JointValue narrowed) {
            HeapCell cell = state.origins.get(var.getIndex());
            if (cell == null || state.repeated.contains(cell.object())
                    || (cell.field() == null && cell.slot() == 1
                        && heapLengths.getOrDefault(cell.object(), -1) != 2)) {
                return;
            }
            state.memory.put(cell, narrowed);
            for (var origin : state.origins.entrySet()) {
                if (cell.equals(origin.getValue())) {
                    state.locals.put(origin.getKey(), narrowed);
                }
            }
        }

        // 引用不等边：若一侧确定为 null 或唯一对象，可从另一侧删除该可能性。
        // 汇总编号可能代表多个具体对象，同号不等于同一具体对象，不能直接排除。
        private JointValue exclude_known(JointState state, JointValue value, JointValue known) {
            if (known.refs().isEmpty() && known.nullable()) {
                return new JointValue(0, value.refs(), false);
            }
            if (!known.nullable() && known.refs().size() == 1) {
                int object = known.refs().iterator().next();
                if (!state.repeated.contains(object)) {
                    var refs = new HashSet<>(value.refs());
                    refs.remove(object);
                    return new JointValue(0, refs, value.nullable());
                }
            }
            return value;
        }

        // order 是 Integer.compare 的结果，取 -1、0 或 1。避免相减比较导致溢出。
        private boolean matches(int order, ConditionExp.Op op, boolean truth) {
            boolean result = switch (op) {
                case EQ -> order == 0;
                case NE -> order != 0;
                case LT -> order < 0;
                case LE -> order <= 0;
                case GT -> order > 0;
                case GE -> order >= 0;
            };
            return result == truth;
        }

        // 一边已知常量时，在另一边的负、零、正三个区间分别检查可行性。
        // 例如 x > -1 排除了全部负数。只使用符号时，x 和 -1 同为负也会被保留。
        private int filter(int sign, int bound, boolean boundOnLeft,
                ConditionExp.Op op, boolean truth) {
            int result = 0;
            for (int bit = 1; bit <= 4; bit <<= 1) {
                if ((sign & bit) == 0) continue;
                IntRange bounds = IntRange.forSign(bit);
                for (int order = Long.compare(bounds.lo(), bound);
                        order <= Long.compare(bounds.hi(), bound); order++) {
                    if (matches(boundOnLeft ? -order : order, op, truth)) {
                        result |= bit;
                        break;
                    }
                }
            }
            return result;
        }

        // 等价类只提供额外约束。沿用原来的符号压缩，任何一边为空就丢弃该边。
        private Optional<SignPair> selectIntegers(Var left, Var right, JointValue x,
                JointValue y, ConditionExp.Op op, boolean truth) {
            int l = x.sign();
            int r = y.sign();
            if (IntEGraph.same(x.term(), y.term())) {
                int common = l & r;
                return common != 0 && matches(0, op, truth)
                        ? Optional.of(new SignPair(common, common)) : Optional.empty();
            }
            if (x.exactConstant() != null && y.exactConstant() != null) {
                return matches(x.exactConstant().compareTo(y.exactConstant()), op, truth)
                        ? Optional.of(new SignPair(l, r)) : Optional.empty();
            }
            if (x.constant() != null) r = filter(r, x.constant(), true, op, truth);
            if (y.constant() != null) l = filter(l, y.constant(), false, op, truth);
            return select_cond(left.getIndex(), right.getIndex(), op, truth, l, r);
        }

        // 计算指定真假边的新状态；null 表示这条边不可达。
        // 整数条件筛选符号对；引用条件筛选对象/null，必要时反向更新有效读取来源。
        private JointState refine_joint(JointState in, ConditionExp cond, boolean truth) {
            // 第 1 步：拿到条件两侧的 Var。IR 已把复杂表达式拆成前面的赋值语句，这里不需要递归解析表达式树。
            // truth 指本次要走真边还是假边，不是整个条件已知的运行时结果。
            Var left = cond.getOperand1();
            Var right = cond.getOperand2();
            // 第 2 步：按操作数类型选择整数条件或引用条件；两种情况都返回一份筛选后的新状态。
            if (!(left.getType() instanceof ReferenceType)) {
                // 整数条件：用比较运算符、边的真假、两侧符号集合筛选可满足约束的组合。
                // 例如 x 原来是 7，在 x > 0 的真边可缩成 4；假边则保留负数和零。
                JointValue x = value(in, left);
                JointValue y = value(in, right);
                var selected = selectIntegers(left, right, x, y, cond.getOperator(), truth);
                // 没有任何可满足条件的组合就返回 null；调用者据此丢弃这条边，而不是传播一个“空但可达”的状态。
                if (selected.isEmpty()) {
                    return null;
                }
                // 只修改副本，避免真边的约束污染假边；把筛选后左右两侧的符号分别写回它们的编号。
                JointState out = in.copy();
                var a = x.term();
                var b = y.term();
                // 在 x == y 的真边（或 != 的假边）临时复用同一句柄，优先保留常量。
                // 不向全局图写入条件等式，否则另一条分支也会错误地认为 x == y。
                if ((cond.getOperator() == ConditionExp.Op.EQ && truth)
                        || (cond.getOperator() == ConditionExp.Op.NE && !truth)) {
                    if (a == null || y.exactConstant() != null) a = b;
                    else b = a;
                }
                var l = x.range().refine(cond.getOperator(), truth, true, y.range());
                var r = y.range().refine(cond.getOperator(), truth, false, x.range());
                if (l == null || r == null) return null;
                JointValue lhs = number(selected.get().left(), a, l).narrowedFrom(x);
                JointValue rhs = number(selected.get().right(), b, r).narrowedFrom(y);
                if (lhs.sign() == 0 || rhs.sign() == 0) return null;
                out.locals.put(left.getIndex(), lhs);
                out.locals.put(right.getIndex(), rhs);
                // 若操作数来自仍有效的唯一字段/数组读取，把约束反馈到堆及其他等值局部量，后续重新读取也能利用条件。
                refine_origin(out, left, out.locals.get(left.getIndex()));
                refine_origin(out, right, out.locals.get(right.getIndex()));
                return out;
            }
            // 第 3 步：引用比较读取两侧可能对象集合，以及各自是否可能为 null。
            JointValue a = value(in, left);
            JointValue b = value(in, right);
            // 把 EQ 真边和 NE 假边统一成相等约束；其余两种组合统一成不等约束。
            boolean equal = (cond.getOperator() == ConditionExp.Op.EQ) == truth;
            // 同一个 Var 与自身比较可以直接判断：x==x 恒真，x!=x 恒假，包括 x 为 null 的情况。
            if (left.equals(right)) {
                return equal ? in.copy() : null;
            }
            // 第 4 步：相等约束只保留双方共有的对象；只有两边都可能为 null，null 才能保留下来。
            if (equal) {
                var refs = new HashSet<>(a.refs());
                refs.retainAll(b.refs());
                boolean nullable = a.nullable() && b.nullable();
                // 既没有共同对象也不能同时为 null，说明相等边不可达。
                if (refs.isEmpty() && !nullable) {
                    return null;
                }
                JointState out = in.copy();
                // 可达时，两侧都限制为同一个交集；这表示抽象可能值相同，并不建立完整的变量关系域。
                var common = new JointValue(0, refs, nullable);
                out.locals.put(left.getIndex(), common);
                out.locals.put(right.getIndex(), common);
                refine_origin(out, left, common);
                refine_origin(out, right, common);
                return out;
            }
            // 第 5 步：不等约束只排除能够确定相同的值，例如另一侧确定为 null 或唯一非汇总对象。
            // 不能直接把两个引用集合做差：集合重叠时仍可能分别取其中两个不同对象。
            JointValue filteredA = exclude_known(in, a, b);
            JointValue filteredB = exclude_known(in, b, a);
            // 某一侧被排除到没有任何可能值时，该不等边不可达。
            if (filteredA.equals(JointValue.BOTTOM) || filteredB.equals(JointValue.BOTTOM)) {
                return null;
            }
            JointState out = in.copy();
            // 第 6 步：在独立副本上保存筛选后的引用值，再尝试反馈来源，最后交给分支调度器传播。
            out.locals.put(left.getIndex(), filteredA);
            out.locals.put(right.getIndex(), filteredB);
            refine_origin(out, left, filteredA);
            refine_origin(out, right, filteredB);
            return out;
        }

        // 静态/special 调用直接解析；虚调用逐个查看当前引用对象的类型，沿继承关系找实现。
        // 这里体现指向结果对调用图的反馈，通常比按声明类型展开全部子类更精确。
        private Set<JMethod> joint_targets(Invoke call, JointState state) {
            if (call.isStatic() || call.isSpecial()) {
                return Set.of(call.getMethodRef().resolve());
            }
            // Tai-e 的分派同时搜索类、父类及接口的 default 方法。
            var exp = (InvokeInstanceExp) call.getInvokeExp();
            var hierarchy = World.get().getClassHierarchy();
            Set<JMethod> targets = new HashSet<>();
            for (int object : value(state, exp.getBase()).refs()) {
                var type = heapTypes.get(object);
                if (type == null) continue;
                var target = hierarchy.dispatch(type, call.getMethodRef());
                if (target != null) {
                    if (type instanceof ClassType cls && target.getDeclaringClass().isInterface()) {
                        target = mostSpecificDefault(cls.getJClass(), target);
                    }
                    targets.add(target);
                }
            }
            return targets;
        }

        private boolean defaultMethod(JMethod method) {
            return !method.isAbstract() && !method.isStatic() && !method.isPrivate();
        }

        // 框架分派可能返回遍历遇到的第一个接口实现。子接口覆盖时选择最具体的实现。
        private JMethod mostSpecificDefault(JClass receiver, JMethod target) {
            var classes = World.get().getClassHierarchy();
            for (var candidate : classes.getAllSubclassesOf(target.getDeclaringClass())) {
                if (!candidate.isInterface() || !classes.isSubclass(candidate, receiver)
                        || !classes.isSubclass(target.getDeclaringClass(), candidate)) continue;
                var method = candidate.getDeclaredMethod(target.getSubsignature());
                if (method != null && defaultMethod(method)) target = method;
            }
            return target;
        }

        // 对每个目标传递 this、实参和堆，登记返回依赖，再使用已经发现的出口。
        // 只登记和调度，不直接递归调用分析器，因此 f 调 g、g 调 f 也通过队列推进。
        private void call_joint(AnalysisNode node, Invoke call, JointState in) {
            // 第 1 步：取调用表达式，用调用前状态解析可能目标。实例调用根据接收者真正可能指向的对象类型选实现。
            var exp = call.getInvokeExp();
            // 一次虚调用可能有多个目标；下面分别建立入口、读取出口，各目标的结果最终在同一调用后位置合流。
            var targets = joint_targets(call, in);
            if (targets.isEmpty() && !call.getMethodRef().getDeclaringClass().isApplication()) {
                externalReturn(node, call, in);
            }
            for (JMethod target : targets) {
                // 第 2 步：库方法和 native 方法改用外部调用模型。
                if (!target.getDeclaringClass().isApplication() || target.isNative()) {
                    externalReturn(node, call, in);
                    continue;
                }
                if (target.isAbstract()) continue;
                MethodContext calleeContext = call_context(node.context(), call, target);
                JointMethod callee = method(calleeContext);
                // 被调返回信息变化时，即使调用处输入未变也必须重新唤醒当前节点。
                // 登记反向依赖：“callee 出口更新后，重新处理当前调用节点”。
                // 这里只记录节点，不直接执行 callee，所以相互递归不会无限压入 Java 调用栈。
                callee.callers.add(node);
                // 继承堆但重新绑定局部变量，防止不同方法的相同编号互相覆盖。
                // 第 4 步：准备被调入口。复制保留当前堆、分配集合和汇总标记，然后清空调用者的局部编号及来源。
                JointState entry = in.copy();
                entry.locals.clear();
                entry.origins.clear();
                // 实例调用把 receiver 的抽象引用写入 callee 的 this；静态方法没有 this，跳过。
                if (exp instanceof InvokeInstanceExp instance && callee.ir.getThis() != null) {
                    entry.locals.put(callee.ir.getThis().getIndex(), value(in, instance.getBase()));
                }
                // 逐个把 caller 中实参的值绑定到 callee 中形参的编号。
                // 例如 caller 的 a 编号是 8，callee 的 x 编号是 0：传的是 a 的值，不是照搬编号 8。
                for (int i = 0; i < exp.getArgCount(); i++) {
                    entry.locals.put(callee.ir.getParam(i).getIndex(), value(in, exp.getArg(i)));
                }
                // 第 5 步：把入口合入 callee 第 0 条 IR 语句的输入并按需入队；这里返回不代表 callee 已经算完。
                propagate(calleeContext, 0, entry);
                // 尚未发现正常返回时不传播调用后状态；出口更新后会通过 callers 重新调度。
                // 第 6 步：如果尚无正常出口，本轮暂停这条调用后的传播。
                // 即使返回值是底，void 方法也可以已经正常返回；要看 exit，而不是单看 returned。
                if (callee.exit == null) {
                    continue;
                }
                // 保留调用者的局部值，只带回出口堆、分配信息和单独的返回值。
                // 第 7 步：使用目前累计的被调结果恢复 caller。先复制调用前状态，保留 caller 自己的局部变量。
                // 这是当前近似结果；callee 以后扩大结果时，反向依赖会让这里再算一次。
                JointState out = in.copy();
                // 返回后旧的堆读取来源失效，保留调用者已读到的局部值。
                out.applyEffects(callee.exit);

                if (call.getResult() != null) {
                    JointValue returned = callee.returned;
                    var contract = contracts.get(target);
                    if (contract != null && returned.sign() != 0) {
                        // 用调用前的实参项实例化已证明的等式。不修改入口、可达性或堆。
                        IntEGraph.Id term = null;
                        try {
                            term = contract.instantiate(graph, param -> {
                                int index = callee.ir.getParams().indexOf(param);
                                var arg = value(in, exp.getArg(index)).term();
                                if (arg == null) throw new IllegalArgumentException("unknown " + param.getName());
                                return arg;
                            });
                        } catch (IllegalArgumentException blocked) {
                            // 主分析的上下文合流可能丢掉证明时的条件。这里只退回普通返回值。
                            // 仅记录 main 的调用位置，避免递归上下文重复刷屏。
                            if (node.context().calls().isEmpty()) {
                                skippedContracts.put(call.getIndex(), "CONTRACT_CALL " + target.getName()
                                        + " SKIPPED line " + call.getLineNumber() + " | " + blocked.getMessage());
                            }
                        }
                        // 初次出现的出口可能只有基例，临时符号为零。此时仍要保留
                        // 2*n 这类通用项，否则调用后的运算会把首次近似误当成常量。
                        if (term != null) {
                            returned = term.exactConstant() == null
                                    ? new JointValue(returned.sign(), Set.of(), false, term, null, returned.range())
                                    : integer(term.exactConstant());
                        }
                    }
                    out.locals.put(call.getResult().getIndex(), returned);
                }
                // 第 9 步：传播到 caller 中调用后的下一条 IR；多个目标、多个前驱都会在 propagate 中取并集。
                propagate(node.context(), node.stmtIndex() + 1, out);
            }
        }

        // 每条 return 同时贡献返回值和出口堆；各返回点及后续输入增长都在这里合并。
        // void 的返回值可以为底，但第一次发现 exit 仍须通知调用者。
        private void return_joint(JointMethod method, Return ret, JointState in) {
            // 第 1 步：读当前 return 的操作数；return; 没有操作数，用底表示“不贡献一个返回值”。
            JointValue returned = ret.getValue() == null ? JointValue.BOTTOM : value(in, ret.getValue());
            // 第 2 步：把当前返回点的值合入这个方法上下文累计的返回值。
            // 例如两个 return 分别返回负数和零，调用者得到的返回值应同时包含两种可能。
            JointValue merged = method.returned.join(returned);
            // 记录返回值是否增加；record.equals 比较抽象内容，不比较对象地址，也不是比较函数。
            boolean changed = !merged.equals(method.returned);
            method.returned = merged;
            // 第 3 步：复制当前返回位置的堆快照；清空 callee 局部量，因为它们不是 caller 的局部变量。
            JointState exit = in.copy();
            // callee 的局部编号不能直接带回 caller；返回值已经在 returned 中单独保存。
            exit.locals.clear();
            exit.origins.clear();
            // 第 4 步：首次正常返回直接建立出口，并强制认为有变化；即使是 void 空函数也要通知调用者可以继续。
            if (method.exit == null) {
                method.exit = exit;
                changed = true;
            } else {
                // 其他返回点或本返回点的新输入与旧出口合流。|= 确保即使返回值已变化，出口堆合流仍然执行。
                changed |= method.exit.merge(exit);
            }
            // 只有返回值或出口堆出现新信息时才重新调度依赖它的调用位置。
            // 第 5 步：只有累计出口或返回值有变化，才重新唤醒登记过的调用节点；相同结果不会无限来回入队。
            if (changed) {
                for (var caller : method.callers) {
                    // 唤醒的是调用语句本身，它会重新读取最新出口，再把结果送到调用后的语句。
                    schedule(caller);
                }
            }
        }

        // 单步调度器：读取节点的最新输入，按 IR 类型选择返回、调用、分支、跳转或普通转移。
        // 每次只处理一个节点，后续计算都进入 worklist，避免递归扩张 Java 调用栈。
        // 一条 switch 没有隐式 fall-through。逐条分派可行的 case，
        // 精确值只走匹配项；无法排除 default 时也要传播到默认出口。
        private void switchJoint(AnalysisNode node, SwitchStmt jump, JointState in) {
            Var selector = jump.getVar();
            var input = value(in, selector);
            Integer exact = input.constant();
            for (var option : jump.getCaseTargets()) {
                int k = option.first();
                if (exact != null && k != exact) continue;
                if ((input.sign() & Num2Set(k)) == 0 || k < input.range().lo() || k > input.range().hi()) continue;
                var selected = in.copy();
                var narrowed = integer(k).narrowedFrom(input);
                selected.locals.put(selector.getIndex(), narrowed);
                refine_origin(selected, selector, narrowed);
                propagate(node.context(), option.second().getIndex(), selected);
                if (exact != null) return;
            }
            propagate(node.context(), jump.getDefaultTarget().getIndex(), in);
        }

        // 初始化一个类时，按父接口优先的顺序初始化声明了 default 方法的接口。
        // 单独访问接口的静态成员时，则只触发实际声明该成员的接口。
        private JointState initializeDefaults(AnalysisNode node, JointState state,
                JClass type, Set<JClass> visited) {
            for (var iface : type.getInterfaces()) {
                if (!iface.isApplication() || !visited.add(iface)) continue;
                state = initializeDefaults(node, state, iface, visited);
                if (state == null) return null;
                if (iface.getDeclaredMethods().stream().anyMatch(this::defaultMethod)) {
                    state = initializeClass(node, state, iface);
                    if (state == null) return null;
                }
            }
            return state;
        }

        // 类初始化也是有副作用的过程调用。第一条主动使用指令等待 <clinit>
        // 的出口堆，再执行原指令。父类先初始化，正在执行的初始化器不会重入。
        private JointState initializeClass(AnalysisNode node, JointState state, JClass type) {
            if (type == null || !type.isApplication() || state.initialized.contains(type)) return state;
            // 先标记此类正在初始化，然后才执行父类和接口。父类若反过来
            // 读取子类的字段，应当看到当时的值，不会提前调用子类的 <clinit>。
            boolean maySkip = state.mayInitialize.contains(type);
            state = state.copy();
            state.initialized.add(type);
            state.mayInitialize.add(type);
            // 合流中已经初始化过的路径，必须保留触发这次使用之前的堆。
            var skipped = maySkip ? state.copy() : null;
            if (!type.isInterface()) {
                state = initializeClass(node, state, type.getSuperClass());
                if (state == null) return skipped;
                state = initializeDefaults(node, state, type, new HashSet<>());
                if (state == null) return skipped;
            }
            var init = type.getClinit();
            if (init != null) {
                var context = new MethodContext(init, List.of(), null);
                var data = method(context);
                data.callers.add(node);
                var entry = state.copy();
                entry.locals.clear();
                entry.origins.clear();
                propagate(context, 0, entry);
                if (data.exit == null) return skipped;
                state.applyEffects(data.exit);
            }
            if (skipped != null) state.merge(skipped);
            return state;
        }

        private JointState beforeUse(AnalysisNode node, Stmt stmt, JointState in) {
            if (node.stmtIndex() == 0 && node.context().method() == World.get().getMainMethod()) {
                in = initializeClass(node, in, node.context().method().getDeclaringClass());
                if (in == null) return null;
            }
            if (stmt instanceof New alloc && alloc.getRValue() instanceof NewInstance instance) {
                return initializeClass(node, in, instance.getType().getJClass());
            }
            if (stmt instanceof Invoke call && call.isStatic()) {
                // Child.f() 可能继承自 Parent。Java 只初始化真正声明该静态方法的类。
                return initializeClass(node, in, call.getMethodRef().resolve().getDeclaringClass());
            }
            FieldAccess field = stmt instanceof LoadField load ? load.getFieldAccess()
                    : stmt instanceof StoreField store ? store.getFieldAccess() : null;
            if (field instanceof StaticFieldAccess) {
                return initializeClass(node, in, field.getFieldRef().resolve().getDeclaringClass());
            }
            return in;
        }

        // java.util.Arrays.fill 的下标范围为 [from, to)，两个参数的版本覆盖全部。
        // 一个抽象槽可能对应多个数组元素。只有覆盖整个槽且数组唯一才允许强写。
        private void fillArray(Invoke call, JointState state) {
            var exp = call.getInvokeExp();
            var arrays = value(state, exp.getArg(0)).refs();
            int last = exp.getArgCount() - 1;
            var replacement = value(state, exp.getArg(last));
            boolean full = last == 1;
            var from = full ? IntRange.point(0) : value(state, exp.getArg(1)).range();
            var to = full ? IntRange.point(Integer.MAX_VALUE) : value(state, exp.getArg(2)).range();
            if (!full && (from.lo() >= to.hi() || exp.getArg(1).equals(exp.getArg(2)))) return;
            for (var object : arrays) {
                int length = heapLengths.getOrDefault(object, -1);
                for (int slot = 0; slot < 2; slot++) {
                    int end = slot == 0 ? 1 : length >= 0 ? length : Integer.MAX_VALUE;
                    if (length == 0 || Math.max(slot, from.lo()) >= Math.min(end, to.hi())) continue;
                    var cell = new HeapCell(object, null, slot);
                    boolean all = full || (from.hi() <= slot && to.lo() >= end);
                    boolean strong = all && arrays.size() == 1 && !state.repeated.contains(object);
                    state.memory.put(cell, strong ? replacement : state.read(cell).join(replacement));
                }
            }
        }

        // 排序只能重新排列已有元素。其它未建模的外部调用可能直接写入传入的 int[]。
        // 不能把调用前的精确数组内容无条件带到调用后，别名也要看到这些写入。
        private void externalArrayEffects(Invoke call, JointState state) {
            var ref = call.getMethodRef();
            var exp = call.getInvokeExp();
            boolean arrays = ref.getDeclaringClass().getName().equals("java.util.Arrays");
            boolean reorder = arrays && (ref.getName().equals("sort") || ref.getName().equals("parallelSort"));
            for (int i = 0; i < exp.getArgCount(); i++) {
                for (int id : value(state, exp.getArg(i)).refs()) {
                    if (!(heapTypes.get(id) instanceof ArrayType type)) continue;
                    var first = new HeapCell(id, null, 0);
                    var rest = new HeapCell(id, null, 1);
                    JointValue newValue;
                    if (reorder) {
                        if (heapLengths.getOrDefault(id, -1) == 1) continue;
                        newValue = state.read(first).join(state.read(rest));
                    } else if (type.elementType() instanceof IntType) {
                        newValue = new JointValue(7, Set.of(), false);
                    } else {
                        continue;
                    }
                    state.memory.put(first, newValue);
                    state.memory.put(rest, newValue);
                }
            }
        }

        // 未建模的库函数可以正常返回任意整数。保留旧局部绑定或返回底都会漏掉分支。
        private void externalReturn(AnalysisNode node, Invoke call, JointState in) {
            var out = in.copy();
            out.origins.clear();
            var ref = call.getMethodRef();
            if (call.isStatic() && ref.getDeclaringClass().getName().equals("java.util.Arrays")
                    && ref.getName().equals("fill")) {
                fillArray(call, out);
            } else {
                externalArrayEffects(call, out);
            }
            Var dest = call.getResult();
            if (dest != null && !(dest.getType() instanceof ReferenceType)) {
                out.locals.put(dest.getIndex(), new JointValue(7, Set.of(), false));
            }
            propagate(node.context(), node.stmtIndex() + 1, out);
        }

        private void step_joint(AnalysisNode node) {
            // 第 1 步：节点由“方法上下文 + IR 下标”组成，先用上下文找方法，再用下标取实际语句。
            JointMethod data = method(node.context());
            Stmt stmt = data.ir.getStmt(node.stmtIndex());
            // 读取输入表里最新的合流结果；队列没有保存旧快照，排队期间收到的所有更新都能在本次用上。
            JointState in = beforeUse(node, stmt, data.inputs.get(node.stmtIndex()));
            if (in == null) return;
            // 第 2 步：return 没有方法内的普通后继，只更新方法出口并通知调用者。
            if (stmt instanceof Return ret) {
                return_joint(data, ret, in);
            } else if (stmt instanceof Invoke call
                    && !call.getMethodRef().getDeclaringClass().getName()
                            .equals("benchmark.internal.Benchmark")) {
                // 第 3 步：普通函数调用交给跨方法传播；不要同时无条件走 i+1，否则会把尚未正常返回的调用当成已返回。
                // Benchmark 的 alloc/test/testSign 被排除，它们是实验标记，后面按不改变程序状态的普通语句经过。
                call_joint(node, call, in);
            } else if (stmt instanceof If branch) {
                // 真、假两边分别筛选；筛选为空的边不进入后继合流。
                // 第 4 步：同一份输入分别尝试真、假两条边；refine_joint 内部复制状态，因此两边互不污染。
                for (boolean truth : new boolean[] {true, false}) {
                    // 先用本条 if 的 ConditionExp 筛选；返回 null 表示该边没有可行抽象状态。
                    JointState selected = refine_joint(in, branch.getCondition(), truth);
                    if (selected != null) {
                        // IR 的 if 表示“条件成立就跳到 target”；不成立才执行 i+1。target 不一定在后面，也可能是循环回边。
                        int next = truth ? branch.getTarget().getIndex() : node.stmtIndex() + 1;
                        // 这里只合流并按需入队，不立即执行后继；循环也通过同一机制逐轮扩大输入直到稳定。
                        if (truth) bindExit(node, selected);
                        propagate(node.context(), next, selected);
                    }
                }
            } else if (stmt instanceof SwitchStmt jump) {
                switchJoint(node, jump, in);
            } else if (stmt instanceof Goto jump) {
                // 第 5 步：goto 无条件跳转，只走 target；不能再额外走顺序下一条。
                propagate(node.context(), jump.getTarget().getIndex(), in);
            // 第 6 步：其余允许顺序执行的语句，先计算执行后状态，再传播到 i+1。
            // canFallThrough 是 IR 的控制流属性，不是条件判断的真假；不可顺序继续的语句不走这条边。
            } else if (stmt.canFallThrough()) {
                propagate(node.context(), node.stmtIndex() + 1,
                        transfer_joint(node.context(), stmt, in));
            }
        }

        // 先绑定 alloc 标号与 New；只是建立索引，不代表扫描到的方法/分配已经可达。
        // 后续沿控制流遇到 New，才在具体 JointState 中记录分配。
        private void index_allocations() {
            for (var c : World.get().getClassHierarchy().applicationClasses().toList()) {
                if (c.getName().equals("benchmark.internal.Benchmark")) {
                    continue;
                }
                for (var method : c.getDeclaredMethods()) {
                    if (method.isAbstract() || method.isNative()) {
                        continue;
                    }
                    Integer pending = null;
                    for (var stmt : method.getIR()) {
                        if (stmt instanceof Invoke call
                                && call.getMethodRef().getDeclaringClass().getName()
                                        .equals("benchmark.internal.Benchmark")
                                && call.getMethodRef().getName().equals("alloc")) {
                            pending = ((IntLiteral) call.getInvokeExp().getArg(0)
                                    .getConstValue()).getValue();
                        } else if (stmt instanceof New allocation && pending != null) {
                            allocationLabels.put(allocation, pending);
                            pending = null;
                        }
                    }
                }
            }
        }

        // 固定点后读取各可达查询位置的输入，而不是只查看方法最后的出口。
        // 相同查询跨上下文合并，内部对象编号转换成输出标号后再去重排序。
        private CourseResult joint_results() {
            // 第 1 步：建立按查询 id 汇总的结果表。一个查询位置可能被多次调用、多个上下文到达，输出时必须合并。
            Map<Integer, Integer> signs = new TreeMap<>();
            Map<Integer, Set<Integer>> pointers = new TreeMap<>();
            // 第 2 步：只遍历分析中建立的上下文及真正到达的语句输入，不扫描不可达语句来伪造查询结果。
            for (var method : methods.values()) {
                for (var entry : method.inputs.entrySet()) {
                    // 只寻找 Benchmark 调用；普通函数调用不是结果输出点。
                    if (!(method.ir.getStmt(entry.getKey()) instanceof Invoke call)
                            || !call.getMethodRef().getDeclaringClass().getName()
                                    .equals("benchmark.internal.Benchmark")) {
                        continue;
                    }
                    var exp = call.getInvokeExp();
                    String name = call.getMethodRef().getName();
                    // alloc 只给分配位置贴标签，不是查询；这里只收集 testSign 和 test。
                    if (!name.equals("test") && !name.equals("testSign")) {
                        continue;
                    }
                    // 第 3 步：第一个实参是固定的查询 id，第二个实参才是要读取抽象值的变量。
                    // 必须读该调用语句的输入状态，不能用整个方法的最后出口替代中途快照。
                    int id = ((IntLiteral) exp.getArg(0).getConstValue()).getValue();
                    JointValue queried = value(entry.getValue(), exp.getArg(1));
                    if (name.equals("testSign")) {
                        // 整数查询：同 id 的符号按位或。例如某次是正数、另一次是零，最终输出正数或零。
                        signs.merge(id, queried.sign(), (a, b) -> a | b);
                    } else {
                        // 引用查询：先拿到该查询对应的输出集合，没有就创建 TreeSet，使标号去重并排序。
                        var set = pointers.computeIfAbsent(id, unused -> new TreeSet<>());
                        for (int object : queried.refs()) {
                            // 内部对象编号可能按上下文区分多个对象；输出前转换成 Benchmark.alloc 标号，不能把内部编号直接交给评测。
                            if (labels.containsKey(object)) {
                                set.add(labels.get(object));
                            }
                        }
                    }
                }
            }
            // 第 4 步：把内部两张结果表转成课程要求的 CourseResult；Set2Str 把符号位编码转为输出字符串。
            var result = new CourseResult();
            signs.forEach((id, sign) -> result.sign(id, Set2Str(sign)));
            // 方法引用等价于对每项执行 (id, objects) -> result.pointsTo(id, objects)。
            pointers.forEach(result::pointsTo);
            return result;
        }

        // 主循环：初始化 main，反复处理状态或返回依赖发生变化的节点；队列为空才汇总结果。
        private CourseResult solve(JMethod main) {
            // 第 1 步：准备循环关系、函数摘要、循环头以及分配位置与标签的对应表。
            if (useGraph) {
                loops = LoopHint.load(main.getIR(), graph);
                contracts = FunctionContract.load();
            }
            indexLoops(main.getIR());
            index_allocations();
            // 第 2 步：从 main 的第 0 条 IR 开始。List.of() 是空调用历史，因为 main 没有 caller。
            // 建立入口数组和元素的抽象对象，长度由 args.length 的读取单独建模。
            propagate(new MethodContext(main, List.of(), null), 0, entryState(main.getIR()));
            // 第 3 步：反复取出需要重算的节点。输入合流、分支回边、被调出口变化都可能产生新任务。
            // 分析的是有限抽象状态的变化，不是按实际输入运行程序；递归程序也由这一个队列推进。
            while (!worklist.isEmpty()) {
                // poll 取出并移除队首节点；如果同一节点在等待时多次收到信息，也只需取一次最新输入处理。
                AnalysisNode node = worklist.poll();
                // 先解除排队标记，节点本次处理期间收到新信息时仍可再次排队。
                queued.remove(node);
                // 第 4 步：处理这一条 IR，并把新信息传播出去；传播可能把其他节点或本节点再次放入队列。
                step_joint(node);
            }
            // 第 5 步：队列为空表示当前所有可达输入与返回依赖都稳定了，再读取查询点结果。
            // 不比较 Function 对象，也不枚举任意参数：固定点针对从 main 实际传播到的上下文和抽象状态。
            skippedContracts.values().forEach(System.out::println);
            return joint_results();
        }
    }

    // CourseAnalysis 调用的唯一公开入口，所有程序均使用 JointState。
    public CourseResult solve() {
        // 从 Tai-e 给出的 main 方法开始联合分析。
        return new CombinedAnalysis().solve(World.get().getMainMethod());
    }
}
