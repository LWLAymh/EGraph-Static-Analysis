package pku;

import pascal.taie.ir.exp.Var;
import pku.IntEGraph.Id;
import pku.IntEGraph.Op;

import java.util.function.Function;

/** Shared int expression grammar. Each annotation supplies its own variable scope. */
interface Expr {
    Id eval(IntEGraph graph, Function<Var, Id> read);

    record Variable(Var var) implements Expr {
        public Id eval(IntEGraph graph, Function<Var, Id> read) { return read.apply(var); }
    }

    record Literal(int n) implements Expr {
        public Id eval(IntEGraph graph, Function<Var, Id> read) { return graph.literal(n); }
    }

    record BinaryExpr(Op op, Expr left, Expr right) implements Expr {
        public Id eval(IntEGraph graph, Function<Var, Id> read) {
            Id result = graph.apply(op, left.eval(graph, read), right.eval(graph, read), false);
            if (result == null) throw new IllegalArgumentException("expression budget exceeded");
            return result;
        }
    }

    final class Parser {
        final Function<String, Var> lookup;
        final String text;
        int pos;

        Parser(Function<String, Var> lookup, String text) {
            this.lookup = lookup;
            this.text = text;
        }

        boolean take(char c) {
            while (pos < text.length() && Character.isWhitespace(text.charAt(pos))) pos++;
            if (pos >= text.length() || text.charAt(pos) != c) return false;
            pos++;
            return true;
        }

        Expr parse() {
            Expr result = sum();
            if (pos != text.length()) throw new IllegalArgumentException("unexpected trailing input");
            return result;
        }

        Expr sum() {
            Expr x = product();
            while (true) {
                if (take('+')) x = new BinaryExpr(Op.ADD, x, product());
                else if (take('-')) x = new BinaryExpr(Op.SUB, x, product());
                else return x;
            }
        }

        Expr product() {
            Expr x = atom();
            while (take('*')) x = new BinaryExpr(Op.MUL, x, atom());
            return x;
        }

        Expr atom() {
            if (take('-')) {
                // -2147483648 是合法的 int，正的 2147483648 却会溢出。
                // 数字与负号一起解析，其他表达式仍表示为 0 - expr。
                while (pos < text.length() && Character.isWhitespace(text.charAt(pos))) pos++;
                int start = pos;
                while (pos < text.length() && Character.isDigit(text.charAt(pos))) pos++;
                if (pos != start) return new Literal(Integer.parseInt("-" + text.substring(start, pos)));
                return new BinaryExpr(Op.SUB, new Literal(0), atom());
            }
            if (take('(')) {
                Expr x = sum();
                if (!take(')')) throw new IllegalArgumentException("missing )");
                return x;
            }
            int start = pos;
            while (pos < text.length() && Character.isJavaIdentifierPart(text.charAt(pos))) pos++;
            if (pos == start) throw new IllegalArgumentException("expected variable or integer");
            String token = text.substring(start, pos);
            return Character.isDigit(token.charAt(0)) ? new Literal(Integer.parseInt(token))
                    : new Variable(lookup.apply(token));
        }
    }
}
