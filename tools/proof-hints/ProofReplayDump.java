import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.PosInOccurrence;
import de.uka.ilkd.key.logic.Semisequent;
import de.uka.ilkd.key.logic.Sequent;
import de.uka.ilkd.key.logic.SequentFormula;
import de.uka.ilkd.key.logic.Term;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.NodeInfo;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.io.AbstractProblemLoader;
import de.uka.ilkd.key.rule.RuleApp;

import java.io.File;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;

/**
 * Replays a KeY 2.11 proof file and dumps all interactive rule applications
 * (NodeInfo.getInteractiveRuleApplication() == true) with their printed target
 * formula / subterm and polarity as JSON.
 *
 * Usage: java ProofReplayDump <proof-file> <output-json>
 *
 * Compiled against main's tools/key-2.11.0-exe.jar (the KeY version that
 * produced the main proofs: 2.11.0, internal e1a85b31e7).
 */
public class ProofReplayDump {
    static String jsonStr(String s) {
        if (s == null) return "null";
        StringBuilder b = new StringBuilder("\"");
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"': b.append("\\\""); break;
                case '\\': b.append("\\\\"); break;
                case '\b': b.append("\\b"); break;
                case '\f': b.append("\\f"); break;
                case '\n': b.append("\\n"); break;
                case '\r': b.append("\\r"); break;
                case '\t': b.append("\\t"); break;
                default:
                    if (c < 0x20) b.append(String.format("\\u%04x", (int) c));
                    else b.append(c);
            }
        }
        return b.append('"').toString();
    }

    static String trimTrailingNewlines(String s) {
        if (s == null) return null;
        return s.trim();
    }

    static class Found {
        Integer formulaNumber;
        boolean inAntec;
        boolean exactParentMatch;
    }

    static Found findInSequent(Sequent seq, Term formula, Boolean hintAntec) {
        Found f = new Found();
        f.inAntec = hintAntec != null ? hintAntec : true;
        int antecSize = seq.antecedent().size();
        // Search the hinted side first.
        if (hintAntec == null || hintAntec) {
            int i = 0;
            for (SequentFormula sf : seq.antecedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = i + 1;
                    f.inAntec = true;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        }
        if (hintAntec == null || !hintAntec) {
            int i = 0;
            for (SequentFormula sf : seq.succedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = antecSize + i + 1;
                    f.inAntec = false;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        }
        // Fallback: search the other side (and then all, in case of hint mismatch).
        if (hintAntec != null && hintAntec) {
            int i = 0;
            for (SequentFormula sf : seq.succedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = antecSize + i + 1;
                    f.inAntec = false;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        } else {
            int i = 0;
            for (SequentFormula sf : seq.antecedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = i + 1;
                    f.inAntec = true;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        }
        return f;
    }

    static String dump(Proof proof) {
        Services services = proof.getServices();
        StringBuilder b = new StringBuilder();
        List<String> stepJsons = new ArrayList<>();
        Deque<Node> stack = new ArrayDeque<>();
        // Depth-first pre-order over the proof tree, preserving child order.
        // Include the root as well in case it carries an applied rule app.
        stack.push(proof.root());
        int interactive = 0;
        int totalNodes = 0;
        while (!stack.isEmpty()) {
            Node n = stack.pop();
            totalNodes++;
            RuleApp app = n.getAppliedRuleApp();
            NodeInfo info = n.getNodeInfo();
            boolean isUi = info != null && info.getInteractiveRuleApplication() && app != null;
            if (isUi) {
                interactive++;
                String ruleName = app.rule() == null ? null : app.rule().name().toString();
                PosInOccurrence pio = null;
                try {
                    pio = app.posInOccurrence();
                } catch (Throwable ignored) {
                }
                StringBuilder sb = new StringBuilder();
                sb.append('{');
                sb.append("\"index\":").append(interactive);
                sb.append(",\"node_serial\":").append(n.serialNr());
                sb.append(",\"parent_serial\":").append(n.parent() == null ? "null" : n.parent().serialNr());
                sb.append(",\"rule\":").append(jsonStr(ruleName));
                sb.append(",\"rule_display\":").append(jsonStr(app.rule() == null ? null : app.rule().displayName()));
                sb.append(",\"app_class\":").append(jsonStr(app.getClass().getSimpleName()));

                String printedFormula = null;
                String printedTerm = null;
                String polarity = null;
                Integer formulaNumber = null;
                Boolean exactMatch = null;
                String internalPos = null;
                Boolean pioAntec = null;
                if (pio != null) {
                    SequentFormula sf = pio.sequentFormula();
                    Term formula = sf == null ? null : sf.formula();
                    Term sub = null;
                    try {
                        sub = pio.subTerm();
                    } catch (Throwable t) {
                        // Fall through with null subterm.
                    }
                    pioAntec = pio.isInAntec();
                    internalPos = pio.posInTerm() == null ? null : pio.posInTerm().toString();
                    if (formula != null) {
                        printedFormula = trimTrailingNewlines(LogicPrinter.quickPrintTerm(formula, services));
                        // In KeY 2.11 Node.sequent() is the pre-state sequent on
                        // which the node's appliedRuleApp is applied (the children
                        // carry the resulting sequents).  Search this sequent to
                        // recover the exact 1-based formula number and polarity.
                        Sequent ownSeq = n.sequent();
                        if (ownSeq != null) {
                            Found f = findInSequent(ownSeq, formula, pioAntec);
                            formulaNumber = f.formulaNumber;
                            exactMatch = f.exactParentMatch;
                            polarity = f.inAntec ? "antecedent" : "succedent";
                            if (f.exactParentMatch) {
                                pioAntec = f.inAntec;
                            }
                        } else {
                            polarity = pioAntec ? "antecedent" : "succedent";
                        }
                    }
                    if (sub != null) {
                        printedTerm = trimTrailingNewlines(LogicPrinter.quickPrintTerm(sub, services));
                    }
                }
                sb.append(",\"formula_number\":").append(formulaNumber == null ? "null" : formulaNumber);
                sb.append(",\"formula_match_sequent\":").append(exactMatch == null ? "null" : exactMatch);
                sb.append(",\"in_antecedent\":").append(pioAntec == null ? "null" : pioAntec);
                sb.append(",\"polarity\":").append(jsonStr(polarity));
                sb.append(",\"pos_in_term_internal\":").append(jsonStr(internalPos));
                sb.append(",\"printed_formula\":").append(jsonStr(printedFormula));
                sb.append(",\"printed_term\":").append(jsonStr(printedTerm));
                sb.append('}');
                stepJsons.add(sb.toString());
            }
            for (int i = n.childrenCount() - 1; i >= 0; i--) {
                stack.push(n.child(i));
            }
        }
        b.append('{');
        b.append("\"ok\":true");
        b.append(",\"closed\":").append(proof.closed());
        b.append(",\"open_goals\":").append(proof.openGoals().size());
        b.append(",\"node_count\":").append(proof.root().countNodes());
        b.append(",\"traversed_nodes\":").append(totalNodes);
        b.append(",\"interactive\":").append(interactive);
        b.append(",\"steps\":[");
        for (int i = 0; i < stepJsons.size(); i++) {
            if (i > 0) b.append(',');
            b.append(stepJsons.get(i));
        }
        b.append("]}");
        return b.toString();
    }

    public static void main(String[] args) {
        Path out = args.length > 1 ? Paths.get(args[1]) : null;
        String result;
        int exit = 0;
        try {
            KeYEnvironment<?> env = KeYEnvironment.load(new File(args[0]));
            Proof p = env.getLoadedProof();
            AbstractProblemLoader.ReplayResult rr = env.getReplayResult();
            List<Throwable> errors = rr == null ? null : rr.getErrorList();
            if (p == null) {
                result = "{\"ok\":false,\"error\":\"no proof loaded\"}";
                exit = 2;
            } else if (errors != null && !errors.isEmpty()) {
                StringBuilder eb = new StringBuilder();
                for (Throwable t : errors) {
                    if (eb.length() > 0) eb.append("; ");
                    eb.append(t.getClass().getName()).append(": ").append(String.valueOf(t.getMessage()));
                }
                // A failed replay still exposes partial nodes; return them separately for diagnostics
                // but mark the proof as failed so callers do not silently trust partial output.
                String dump = dump(p);
                result = "{\"ok\":false,\"error\":" + jsonStr(eb.toString())
                    + ",\"partial\":" + dump + "}";
                exit = 3;
            } else {
                result = dump(p);
            }
        } catch (Throwable t) {
            StringWriter sw = new StringWriter();
            t.printStackTrace(new PrintWriter(sw));
            result = "{\"ok\":false,\"error\":" + jsonStr(t.toString())
                + ",\"stack\":" + jsonStr(sw.toString()) + "}";
            exit = 1;
        }
        try {
            if (out != null) {
                Files.write(out, result.getBytes(StandardCharsets.UTF_8));
            } else {
                System.out.println(result);
            }
        } catch (Throwable t) {
            t.printStackTrace();
            exit = 4;
        }
        System.exit(exit);
    }
}
