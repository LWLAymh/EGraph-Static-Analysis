package pku;

import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Binary;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.Unary;

import java.util.HashMap;
import java.util.Map;

/**
 * Recover short arithmetic expressions from straight-line three-address code.
 * These are only suggestions for the verifier. A missing value forgets the term.
 */
final class CandidateTerms {
    private final Map<Var, String> terms = new HashMap<>();

    CandidateTerms(Iterable<Var> inputs) {
        for (Var v : inputs) terms.put(v, v.getName());
    }

    private String read(Var v) {
        if (v.isConst() && v.getConstValue() instanceof IntLiteral n) return Integer.toString(n.getValue());
        return terms.get(v);
    }

    // 每个复合项都带一对外括号。放在等式最外层时可以去掉，方便去重。
    String expression(Var v) {
        String raw = read(v);
        return raw != null && raw.startsWith("(") ? raw.substring(1, raw.length() - 1) : raw;
    }

    void transfer(Stmt stmt) {
        if (!(stmt.getDef().orElse(null) instanceof Var v)) return;
        String term = null;
        if (stmt instanceof AssignLiteral assign && assign.getRValue() instanceof IntLiteral n) {
            term = Integer.toString(n.getValue());
        } else if (stmt instanceof Copy copy) {
            term = read(copy.getRValue());
        } else if (stmt instanceof Unary unary && unary.getRValue() instanceof NegExp neg) {
            String arg = read(neg.getOperand());
            if (arg != null) term = "(-" + arg + ")";
        } else if (stmt instanceof Binary binary && binary.getRValue() instanceof ArithmeticExp exp) {
            String a = read(exp.getOperand1()), b = read(exp.getOperand2());
            if (a != null && b != null) {
                String op = switch (exp.getOperator()) {
                    case ADD -> " + ";
                    case SUB -> " - ";
                    case MUL -> " * ";
                    default -> null;
                };
                if (op != null) term = "(" + a + op + b + ")";
            }
        }
        if (term == null || term.length() > 120) terms.remove(v);
        else terms.put(v, term);
    }
}
