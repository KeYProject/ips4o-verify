import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import org.key_project.util.collection.ImmutableList;
import java.nio.file.*;
import java.util.*;

// Drv13 in.proof out.proof dumpdir   env: AUTO="serial:steps,..|all:steps"  SCRIPT=kps SEL=serials(comma)|all
public class DrvS {
  static String txt(Goal g, KeYEnvironment<?> env) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices()); }
  public static void main(String[] a) throws Exception {
    if (System.getenv("NOORIGIN") != null) { de.uka.ilkd.key.settings.ProofIndependentSettings.DEFAULT_INSTANCE.getTermLabelSettings().setUseOriginLabels(false); System.out.println("NOORIGIN set"); }
    KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(Paths.get(a[0]));
    Proof p = env.getLoadedProof(); ENV = env;
    System.out.println("LOADED open " + p.openGoals().size());
    if (System.getenv("PRUNE") != null) { for (String sn : System.getenv("PRUNE").split(",")) { int sr = Integer.parseInt(sn.trim()); Node nd = null; java.util.ArrayDeque<Node> st = new java.util.ArrayDeque<>(); st.push(p.root()); while (!st.isEmpty()) { Node x = st.pop(); if (x.serialNr() == sr) { nd = x; break; } for (int ci = 0; ci < x.childrenCount(); ci++) st.push(x.child(ci)); } if (nd == null) { System.out.println("PRUNE notfound " + sr); continue; } p.pruneProof(nd); System.out.println("PRUNED " + sr + " open " + p.openGoals().size()); } }
    if (System.getenv("NOTACLET0") != null) for (Goal g : p.openGoals()) for (String tn : System.getenv("NOTACLET0").split(",")) { var ap = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap != null) { g.ruleAppIndex().tacletIndex().remove(ap); g.ruleAppIndex().clearIndexes(); System.out.println("NOTACLET0 " + g.node().serialNr() + " " + tn); } }
    ENV = env; String scr = System.getenv("SCRIPT"); String sel = System.getenv("SEL"); Map<String,String> smap = new HashMap<>(); if (System.getenv("SMAP")!=null) for (String l : Files.readAllLines(Paths.get(System.getenv("SMAP")))) { String[] q=l.trim().split("\\s+"); if (q.length==2) smap.put(q[0],q[1]); } if (scr==null && !smap.isEmpty()) scr="MAP";
    if (scr != null) {
      Set<String> ss = sel == null ? null : new HashSet<>(Arrays.asList(sel.split(",")));
      List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g);
      for (Goal g : gs) { if (!p.openGoals().contains(g)) continue;
        if (ss != null && ss.contains("match")) { if (!under(g, null)) continue; } else
        if (ss != null && !ss.contains("all") && !ss.contains("" + g.node().serialNr())) continue; String sc = smap.isEmpty()? scr : smap.get("" + g.node().serialNr()); if (sc == null) continue;
        try { var eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p); eng.setInitiallySelectedGoal(g); eng.execute(env.getUi(), Paths.get(sc)); }
        catch (Exception e) { Throwable c=e; while(c.getCause()!=null) c=c.getCause(); System.out.println("CAUSE " + c); System.out.println("SCRIPT ERR " + g.node().serialNr() + " " + e.toString().substring(0, Math.min(3000, e.toString().length()))); } }
      System.out.println("SCRIPT done open " + p.openGoals().size());
    }
    if (System.getenv("HIDES") != null) for (String spec : System.getenv("HIDES").split(";;")) {
      String[] q = spec.split("\\|\\|\\|"); java.util.regex.Pattern showp = java.util.regex.Pattern.compile(q[0]); boolean left = q[1].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[2]);
      final String tn = left ? "hide_left" : "hide_right";
      List<Goal> gl = new ArrayList<>(); for (Goal g : p.openGoals()) gl.add(g);
      for (Goal g0 : gl) { Goal g = g0;
        boolean isShow = false; for (var f : g.sequent().succedent().asList()) { String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ").trim(); if (showp.matcher(fl).find()) isShow = true; }
        if (!isShow) continue; int n = 0;
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        while (true) {
          org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
          org.key_project.prover.sequent.SequentFormula tgt = null;
          for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
            String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ").trim();
            if (pat.matcher(fl).find() && !(!left && showp.matcher(fl).find())) { tgt = f; break; } }
          if (tgt == null) break;
          org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(tgt, org.key_project.logic.PosInTerm.getTopLevel(), left);
          org.key_project.util.collection.ImmutableList<de.uka.ilkd.key.rule.TacletApp> apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv);
          if (apps.isEmpty()) break;
          g = g.apply(apps.head().tryToInstantiate(sv)).head(); n++;
        }
        System.out.println("HIDDEN " + g0.node().serialNr() + " " + n);
      }
    }
    if (System.getenv("PEEK") != null) for (Goal g : p.openGoals()) { try { var ra = g.getRuleAppManager().next(); System.out.println("PEEK " + g.node().serialNr() + " " + (ra == null ? "null" : ra.rule().name() + " @ " + (ra.posInOccurrence()==null?"-":de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) ra.posInOccurrence().subTerm(), env.getServices()).replaceAll("\\s+"," ")))); } catch (Throwable t) { System.out.println("PEEK ERR " + t); } }
    if (System.getenv("DIVFIX") != null) divfix(p, env, Integer.parseInt(System.getenv("DIVFIX")));
    if (System.getenv("MODFIX") != null) modfix(p, env, Integer.parseInt(System.getenv("MODFIX")));
    if (System.getenv("FIXCA") != null) fixca(p, env, System.getenv("FIXCA"));
    if (System.getenv("NOTACLET") != null) for (Goal g : p.openGoals()) for (String tn : System.getenv("NOTACLET").split(",")) { var ap = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap != null) { g.ruleAppIndex().tacletIndex().remove(ap); g.ruleAppIndex().clearIndexes(); System.out.println("NOTACLET " + g.node().serialNr() + " " + tn); } }
    if (System.getenv("PLAN") != null) for (String st : System.getenv("PLAN").split(System.getenv("PLANSEP") == null ? "," : System.getenv("PLANSEP"))) {
      op(p, env, st);
      System.out.println("PLAN " + st + " open " + p.openGoals().size()); System.out.flush();
    }
    String au = System.getenv("AUTO");
    String[] strr = System.getenv("STRATR") == null ? new String[0] : System.getenv("STRATR").split(";", -1); int rix = 0;
    if (au != null) for (String rd : au.split(",")) {
      if (rix < strr.length && !strr[rix].isEmpty()) for (String kv : strr[rix].split(",")) { String[] q = kv.split("="); de.uka.ilkd.key.strategy.StrategyProperties sp = p.getSettings().getStrategySettings().getActiveStrategyProperties(); sp.setProperty(q[0], q[1]); de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettings(p, sp); p.setActiveStrategy(p.getServices().getProfile().getDefaultStrategyFactory().create(p, sp)); System.out.println("STRAT " + q[0] + "=" + p.getSettings().getStrategySettings().getActiveStrategyProperties().getProperty(q[0])); }
      rix++;
      p.getSettings().getStrategySettings().setMaxSteps(Integer.parseInt(rd));
      List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g);
      for (Goal g : gs) { if (!p.openGoals().contains(g)) continue; if (!under(g, selset())) continue;
        env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(g)); }
      System.out.println("AUTO " + rd + " open " + p.openGoals().size()); System.out.flush();
    }
    Path dd = Paths.get(a[2]); Files.createDirectories(dd); DUMPING = true;
    for (Goal g : p.openGoals()) { if (!under(g, selset())) continue; String t = txt(g, env); Files.writeString(dd.resolve("g" + g.node().serialNr() + ".txt"), t);
      int k = t.indexOf("==>"); String su = t.substring(k).replaceAll("\\s+"," ");
      System.out.println("  G " + g.node().serialNr() + " len=" + t.length() + " " + su.substring(0, Math.min(300, su.length())));
      if (System.getenv("LAST") != null) { Node n = g.node(); StringBuilder sb = new StringBuilder(); for (int i = 0; i < Integer.parseInt(System.getenv("LAST")) && n != null; i++) { n = n.parent(); if (n != null && n.getAppliedRuleApp() != null) sb.insert(0, n.getAppliedRuleApp().rule().name() + " "); } System.out.println("    LAST " + sb); }
      if (System.getenv("PATHS") != null) { StringBuilder sb = new StringBuilder(); Node n = g.node(); while (n != null) { String bl = n.getNodeInfo().getBranchLabel(); if (bl != null) sb.insert(0, " / [" + n.serialNr() + "] " + bl); n = n.parent(); } System.out.println("    PATH" + sb);
        String lab = System.getenv("LABEL"); if (lab != null) { Node m = g.node(); while (m != null && (m.getNodeInfo().getBranchLabel() == null || !m.getNodeInfo().getBranchLabel().contains(lab))) m = m.parent(); if (m != null) System.out.println("    AT-LABEL\n" + de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(m.sequent(), env.getServices())); } } }
    System.out.println("OPEN " + p.openGoals().size());
    ProofSaver.saveToFile(Paths.get(a[1]), p);
  }

  static void op(Proof p, KeYEnvironment<DefaultUserInterfaceControl> env, String st) throws Exception {
      char c = st.charAt(0); String arg = st.substring(1);
      if (c == 'A') { p.getSettings().getStrategySettings().setMaxSteps(Integer.parseInt(arg)); List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g); for (Goal g : gs) { if (!p.openGoals().contains(g)) continue; if (!under(g, selset())) continue; env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(g)); } }
      else if (c == 'a') { p.getSettings().getStrategySettings().setMaxSteps(Integer.parseInt(arg)); List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g); for (Goal g : gs) { if (!p.openGoals().contains(g)) continue; if (!under(g, selset())) continue; System.out.println("AUTOMATIC " + g.node().serialNr() + " " + g.isAutomatic()); g.setEnabled(true); env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(g)); } }
      else if (c == 'q') { for (Goal g : p.openGoals()) { if (!under(g, selset())) continue; java.util.LinkedHashMap<String, List<de.uka.ilkd.key.logic.JTerm>> m = new java.util.LinkedHashMap<>(); for (var sf : g.sequent()) collAll((de.uka.ilkd.key.logic.JTerm) sf.formula(), p, m, arg); for (var e : m.entrySet()) if (e.getValue().size() > 1) for (int i = 1; i < e.getValue().size(); i++) System.out.println("TDIFF " + g.node().serialNr() + " " + e.getKey() + " :: " + tdiff(e.getValue().get(0), e.getValue().get(i)) + " | ops " + e.getValue().get(0).op().getClass().getSimpleName() + "@" + System.identityHashCode(e.getValue().get(0).op()) + " " + e.getValue().get(i).op().getClass().getSimpleName() + "@" + System.identityHashCode(e.getValue().get(i).op())); } }
      else if (c == 'D') divfix(p, env, Integer.parseInt(arg));
      else if (c == 'M') modfix(p, env, Integer.parseInt(arg));
      else if (c == 'R') andsplit(p, env, Integer.parseInt(arg));
      else if (c == 'Q') permeq(p, env, Integer.parseInt(arg));
      else if (c == 'C') concatPerm(p, env, Integer.parseInt(arg));
      else if (c == 'I') anyint(p, env, Integer.parseInt(arg));
      else if (c == 'F') itesplit(p, env, Integer.parseInt(arg));
      else if (c == 'V') { SELOV = arg; }
      else if (c == 'W') { MATCH = arg; if (System.getenv("WDBG") != null) for (Goal g : p.openGoals()) { StringBuilder sb = new StringBuilder(); for (var f : g.sequent().succedent().asList()) sb.append(pr(p, (de.uka.ilkd.key.logic.JTerm) f.formula())).append(" ;; "); System.out.println("  WD " + g.node().serialNr() + " sel=" + under(g, null) + " " + sb.substring(0, Math.min(250, sb.length()))); } }
      else if (c == 'E') eqinst(p, env, Integer.parseInt(arg));
      else if (c == 'U') uinst(p, env, arg);
      else if (c == 'P') pruneTo(p, arg);
      else if (c == 'X') refl(p);
      else if (c == 'O') unify(p, env, Integer.parseInt(arg));
      else if (c == 'L') eqchain(p, env);
      else if (c == 'o') unifyGoal(p, env, Integer.parseInt(arg));
      else if (c == 'K') kcut(p, env, arg);
      else if (c == 'J') ksplit(p, env, arg);
      else if (c == 'V') vdiag(p);
      else if (c == 'G') gapply(p, env, arg);
      else if (c == 'T') tinst(p, env, arg);
      else if (c == 'H') happly(p, env, arg);
      else if (c == 'B') udep(p, env, arg);
      else if (c == 'Z') { var kp = java.util.regex.Pattern.compile(arg); int n = 0; List<Goal> td = new ArrayList<>(); for (Goal g : p.openGoals()) td.add(g); for (Goal g : td) { if (!under(g, selset())) continue; hideExcept(p, g, null, kp); n++; } System.out.println("ZHIDE " + n + " open " + p.openGoals().size()); }
      else if (c == 'Y') { for (Goal g : p.openGoals()) for (String tn : arg.split("\\+")) { if (g.ruleAppIndex().tacletIndex().lookup(tn) == null) { var tc = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name(tn)); if (tc != null) { g.ruleAppIndex().tacletIndex().add(de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(tc)); g.ruleAppIndex().clearIndexes(); } } } }
      else if (c == 'F') fixca(p, env, arg);
      else if (c == 'S') { String[] q = arg.split("="); de.uka.ilkd.key.strategy.StrategyProperties sp = p.getSettings().getStrategySettings().getActiveStrategyProperties(); sp.setProperty(q[0], q[1]); de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettings(p, sp); p.setActiveStrategy(p.getServices().getProfile().getDefaultStrategyFactory().create(p, sp)); }
      else if (c == 'N') { for (Goal g : p.openGoals()) for (String tn : arg.split("\\+")) { var ap = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap != null) { g.ruleAppIndex().tacletIndex().remove(ap); g.ruleAppIndex().clearIndexes(); } } }
  }
  static String SELOV = null;
  static java.util.Set<Integer> selset() { String s = SELOV != null ? (SELOV.isEmpty() ? null : SELOV) : System.getenv("AUTOSEL"); if (s == null) return null; java.util.Set<Integer> r = new java.util.HashSet<>(); for (String x : s.split(",")) r.add(Integer.parseInt(x.trim())); return r; }
  static KeYEnvironment<?> ENV; static boolean DUMPING = false; static String MATCH = null;
  static boolean under(Goal g, java.util.Set<Integer> ss) {
    String m = DUMPING ? null : (MATCH != null ? (MATCH.isEmpty() ? null : MATCH) : System.getenv("AUTOMATCH"));
    boolean whole = m != null && m.startsWith("A:"); if (whole) m = m.substring(2);
    boolean left = m != null && m.startsWith("L:"); if (left) m = m.substring(2);
    if (m != null) { StringBuilder sb = new StringBuilder(); for (var f : (whole ? g.sequent().asList() : left ? g.sequent().antecedent().asList() : g.sequent().succedent().asList())) sb.append(de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), ENV.getServices()).replaceAll("\\s+", " ").trim()).append(" ;; ");
      boolean neg = m.startsWith("!"); boolean hit = java.util.regex.Pattern.compile(neg ? m.substring(1) : m).matcher(sb).find(); if (hit == neg) return false; }
    if (ss == null) return true; Node n = g.node(); while (n != null) { if (ss.contains(n.serialNr())) return true; n = n.parent(); } return false; }
  static void collectMods(de.uka.ilkd.key.logic.JTerm t, java.util.LinkedHashSet<de.uka.ilkd.key.logic.JTerm> out, String den) {
    String on = t.op().name().toString();
    if (((on.equals("mod") && t.arity() == 2 && t.sub(1).toString().equals(den)) || (on.equals("moduloInt") && t.arity() == 1)) && t.freeVars().isEmpty() && !t.containsJavaBlockRecursive()) out.add(t);
    for (int i = 0; i < t.arity(); i++) collectMods(t.sub(i), out, den);
  }
  static void modfix(Proof p, KeYEnvironment<?> env, int steps) throws Exception {
    var services = p.getServices(); var tb = services.getTermBuilder();
    de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
    de.uka.ilkd.key.logic.JTerm den = tb.zTerm(4294967296L); de.uka.ilkd.key.logic.JTerm half = tb.zTerm(2147483648L);
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    int nok = 0, nfail = 0;
    for (Goal g0 : todo) { if (!under(g0, selset())) continue;
      Goal g = g0; java.util.Set<String> tried = new java.util.HashSet<>();
      while (g != null && p.openGoals().contains(g)) {
        java.util.LinkedHashSet<de.uka.ilkd.key.logic.JTerm> ds = new java.util.LinkedHashSet<>();
        for (var sf : g.sequent()) collectMods((de.uka.ilkd.key.logic.JTerm) sf.formula(), ds, den.toString());
        de.uka.ilkd.key.logic.JTerm pick = null;
        for (var d : ds) if (!tried.contains(d.toString())) { pick = d; break; }
        if (pick == null) break;
        tried.add(pick.toString());
        List<de.uka.ilkd.key.logic.JTerm> cands = new ArrayList<>();
        if (pick.op().name().toString().equals("moduloInt")) { if (de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(pick.sub(0), services).contains("4294967296")) { cands.add(tb.zero()); cands.add(pick.sub(0)); } else { cands.add(pick.sub(0)); cands.add(tb.zero()); } }
        else { de.uka.ilkd.key.logic.JTerm a = pick.sub(0); cands.add(a); cands.add(tb.add(a, tb.zTerm(-4294967296L))); cands.add(tb.add(a, den)); }
        boolean ok = false;
        for (de.uka.ilkd.key.logic.JTerm v : cands) {
          de.uka.ilkd.key.rule.NoPosTacletApp app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
          var sv = app.uninstantiatedVars().iterator().next();
          de.uka.ilkd.key.logic.JTerm f = tb.equals(pick, v);
          de.uka.ilkd.key.rule.TacletApp a2 = app.addCheckedInstantiation(sv, f, services, true);
          Node cutNode = g.node();
          ImmutableList<Goal> res = g.apply(a2);
          Goal show = null, use = null;
          for (Goal c : res) { boolean inSucc = false; for (var sf : c.sequent().succedent()) if (sf.formula().equals(f)) inSucc = true; if (inSucc) show = c; else use = c; }
          p.getSettings().getStrategySettings().setMaxSteps(steps);
          env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(show));
          if (isClosedBelow(cutNode, use)) { ok = true; g = use; System.out.println("MODFIX " + g0.node().serialNr() + " " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(pick, services).replaceAll("\\s+"," ")); break; }
          p.pruneProof(cutNode);
          g = null; for (Goal og : p.openGoals()) if (og.node() == cutNode) g = og;
        }
        if (ok) nok++; else { nfail++; System.out.println("MODFAIL " + g0.node().serialNr() + " " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(pick, services).replaceAll("\\s+"," ")); }
      }
    }
    System.out.println("MODFIX done ok=" + nok + " fail=" + nfail + " open " + p.openGoals().size());
  }
  static void andsplit(Proof p, KeYEnvironment<?> env, int max) {
    int n = 0; boolean changed = true;
    while (changed && n < max) { changed = false;
      List<Goal> gl = new ArrayList<>(); for (Goal g : p.openGoals()) gl.add(g);
      for (Goal g : gl) { if (!under(g, selset())) continue;
        for (var sf : g.sequent().succedent().asList()) {
          if (!sf.formula().op().name().toString().equals("and")) continue;
          var pio = new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), false);
          de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
          var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("andRight"); } }, pio, sv);
          if (apps.isEmpty()) continue;
          g.apply(apps.head().tryToInstantiate(sv)); n++; changed = true; break;
        }
      }
    }
    System.out.println("ANDSPLIT " + n + " open " + p.openGoals().size());
  }
  static void permeq(Proof p, KeYEnvironment<?> env, int steps) {
    var services = p.getServices(); var tb = services.getTermBuilder();
    de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    int nok = 0, nfail = 0;
    for (Goal g0 : todo) { if (!under(g0, selset())) continue;
      Goal g = g0;
      for (var sf : g0.sequent().succedent().asList()) {
        de.uka.ilkd.key.logic.JTerm t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
        if (!t.op().name().toString().equals("seqPerm")) continue;
        if (g == null || !p.openGoals().contains(g)) break;
        de.uka.ilkd.key.rule.NoPosTacletApp app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
        var sv = app.uninstantiatedVars().iterator().next();
        de.uka.ilkd.key.logic.JTerm f = tb.equals(t.sub(0), t.sub(1));
        de.uka.ilkd.key.rule.TacletApp a2 = app.addCheckedInstantiation(sv, f, services, true);
        Node cutNode = g.node();
        ImmutableList<Goal> res = g.apply(a2);
        Goal show = null, use = null;
        for (Goal c : res) { boolean inSucc = false; for (var sf2 : c.sequent().succedent()) if (sf2.formula().equals(f)) inSucc = true; if (inSucc) show = c; else use = c; }
        p.getSettings().getStrategySettings().setMaxSteps(steps);
        env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(show));
        if (isClosedBelow(cutNode, use)) { nok++; g = use; System.out.println("PERMEQ ok " + g0.node().serialNr());
          try {
            org.key_project.prover.sequent.SequentFormula eqf = null; String fsx = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(f, services); for (var a : use.sequent().antecedent().asList()) if (de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) a.formula(), services).equals(fsx)) eqf = a;
            org.key_project.prover.sequent.SequentFormula pf = null; for (var a : use.sequent().succedent().asList()) if (a.formula().equals(t)) pf = a;
            System.out.println("PERMEQ dbg eqf=" + (eqf != null) + " pf=" + (pf != null) + " useOpen=" + p.openGoals().contains(use));
            if (eqf != null && pf != null) {
              var pio = new org.key_project.prover.sequent.PosInOccurrence(pf, org.key_project.logic.PosInTerm.getTopLevel().down(0), false);
              de.uka.ilkd.key.java.Services svu = p.getServices().getOverlay(use.getLocalNamespaces());
              var apps = use.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("applyEq"); } }, pio, svu);
              boolean done = false;
              for (var ap : apps) { for (var inst : ap.findIfFormulaInstantiations(use.sequent(), svu)) {
                  if (inst.assumesFormulaInstantiations() != null && inst.assumesFormulaInstantiations().head().getSequentFormula() == eqf) {
                    var r = use.apply(inst.tryToInstantiate(svu)); g = r.head(); done = true; break; } } if (done) break; }
              System.out.println("PERMEQ applyEq " + done);
              if (done) {
                org.key_project.prover.sequent.SequentFormula pf2 = null; for (var a : g.sequent().succedent().asList()) if (a.formula().op().name().toString().equals("seqPerm") && de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(((de.uka.ilkd.key.logic.JTerm) a.formula()).sub(0), services).equals(de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(((de.uka.ilkd.key.logic.JTerm) a.formula()).sub(1), services))) pf2 = a;
                System.out.println("PERMEQ pf2 " + (pf2 != null));
                if (pf2 != null) { String x0 = ((de.uka.ilkd.key.logic.JTerm) pf2.formula()).sub(0).toString(), x1 = ((de.uka.ilkd.key.logic.JTerm) pf2.formula()).sub(1).toString(); int k = 0; while (k < Math.min(x0.length(), x1.length()) && x0.charAt(k) == x1.charAt(k)) k++; System.out.println("PERMEQ diff at " + k + ": " + x0.substring(Math.max(0,k-80), Math.min(x0.length(), k+120)) + " ||| " + x1.substring(Math.max(0,k-80), Math.min(x1.length(), k+120))); }
                if (pf2 != null) { var pio2 = new org.key_project.prover.sequent.PosInOccurrence(pf2, org.key_project.logic.PosInTerm.getTopLevel(), false);
                  de.uka.ilkd.key.java.Services sv2 = p.getServices().getOverlay(g.getLocalNamespaces());
                  var a2s = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("seqPermRefl"); } }, pio2, sv2);
                  if (!a2s.isEmpty()) { g = g.apply(a2s.head().tryToInstantiate(sv2)).head(); System.out.println("PERMEQ refl"); } else System.out.println("PERMEQ norefl");
                  // close true
                  for (var a : g.sequent().succedent().asList()) if (a.formula().op() == de.uka.ilkd.key.logic.op.Junctor.TRUE) { var pio3 = new org.key_project.prover.sequent.PosInOccurrence(a, org.key_project.logic.PosInTerm.getTopLevel(), false); de.uka.ilkd.key.java.Services sv3 = p.getServices().getOverlay(g.getLocalNamespaces()); var c3 = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("closeTrue"); } }, pio3, sv3); if (!c3.isEmpty()) { g.apply(c3.head().tryToInstantiate(sv3)); System.out.println("PERMEQ closed"); g = null; } break; }
                }
              }
            }
          } catch (Throwable ex) { System.out.println("PERMEQ post-err " + ex); }
          if (g == null) break; }
        else { nfail++; p.pruneProof(cutNode); g = null; for (Goal og : p.openGoals()) if (og.node() == cutNode) g = og; System.out.println("PERMEQ fail " + g0.node().serialNr()); }
      }
    }
    System.out.println("PERMEQ done ok=" + nok + " fail=" + nfail + " open " + p.openGoals().size());
  }
  static String pr(Proof p, de.uka.ilkd.key.logic.JTerm t) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(t, p.getServices()).replaceAll("\\s+", " ").trim(); }
  static de.uka.ilkd.key.rule.TacletApp findAt(Goal g, Proof p, String name, org.key_project.prover.sequent.PosInOccurrence pio) {
    de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
    var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(name); } }, pio, sv);
    for (var a : apps) { var r = a.tryToInstantiate(sv); if (r != null) return r; }
    return null;
  }
  /** cut formula f on goal g; auto on show branch; returns use goal or null (pruned) */
  static Goal cutProve(Proof p, KeYEnvironment<?> env, Goal g, de.uka.ilkd.key.logic.JTerm f, int steps) {
    var services = p.getServices();
    de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
    de.uka.ilkd.key.rule.NoPosTacletApp app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
    var sv = app.uninstantiatedVars().iterator().next();
    de.uka.ilkd.key.rule.TacletApp a2 = app.addCheckedInstantiation(sv, f, services, true);
    Node cutNode = g.node();
    ImmutableList<Goal> res = g.apply(a2);
    Goal show = null, use = null;
    for (Goal c : res) { boolean inSucc = false; for (var sf2 : c.sequent().succedent()) if (sf2.formula().equals(f)) inSucc = true; if (inSucc) show = c; else use = c; }
    if (KEEP != null) show = hideExcept(p, show, f, KEEP);
    p.getSettings().getStrategySettings().setMaxSteps(steps);
    env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(show));
    if (isClosedBelow(cutNode, use)) return use;
    p.pruneProof(cutNode); return null;
  }
  static java.util.regex.Pattern KEEP = null;
  static Goal hideExcept(Proof p, Goal g, de.uka.ilkd.key.logic.JTerm f, java.util.regex.Pattern keep) {
    var sv = p.getServices();
    boolean changed = true;
    while (changed) { changed = false;
      for (boolean ante : new boolean[]{true, false}) {
        for (var sf : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) {
          var t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
          if (!ante && f != null && t.equals(f)) continue;
          if (!ante && keep.matcher(pr(p, t)).find() && (keep.pattern().contains("null") || !pr(p, t).contains(" = null"))) continue;
          if (ante && keep.matcher(pr(p, t)).find()) continue;
          var pio = new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), ante);
          String tn = ante ? "hide_left" : "hide_right";
          var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv.getOverlay(g.getLocalNamespaces()));
          if (apps.isEmpty()) continue;
          g = g.apply(apps.head()).head(); changed = true; break;
        }
        if (changed) break;
      }
    }
    return g;
  }
  static Goal cutSplitProve(Proof p, KeYEnvironment<?> env, Goal g, de.uka.ilkd.key.logic.JTerm f, de.uka.ilkd.key.logic.JTerm idx, int steps) {
    var services = p.getServices();
    de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
    de.uka.ilkd.key.rule.NoPosTacletApp app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
    var sv0 = app.uninstantiatedVars().iterator().next();
    de.uka.ilkd.key.rule.TacletApp a2 = app.addCheckedInstantiation(sv0, f, services, true);
    Node cutNode = g.node();
    ImmutableList<Goal> res = g.apply(a2);
    Goal show = null, use = null;
    for (Goal c : res) { boolean inSucc = false; for (var sf2 : c.sequent().succedent()) if (sf2.formula().equals(f)) inSucc = true; if (inSucc) show = c; else use = c; }
    try {
      org.key_project.prover.sequent.SequentFormula pf = null; for (var x : show.sequent().succedent().asList()) if (x.formula().equals(f)) pf = x;
      var pio = new org.key_project.prover.sequent.PosInOccurrence(pf, org.key_project.logic.PosInTerm.getTopLevel().down(0), false);
      de.uka.ilkd.key.java.Services sv = services.getOverlay(show.getLocalNamespaces());
      var apps = show.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("seqDef_split"); } }, pio, sv);
      var ap = apps.head();
      org.key_project.logic.op.sv.SchemaVariable isv = null; for (var x : ap.uninstantiatedVars()) if (x.name().toString().equals("idx")) isv = x;
      var ap2 = ap.addCheckedInstantiation(isv, idx, sv, true);
      ap2 = ap2.tryToInstantiate(sv);
      show = show.apply(ap2).head();
    } catch (Throwable ex) { System.out.println("SPLITPROVE err " + ex); }
    p.getSettings().getStrategySettings().setMaxSteps(steps);
    env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(show));
    if (isClosedBelow(cutNode, use)) return use;
    p.pruneProof(cutNode); return null;
  }
  /** rewrite subterm at pio (in succedent formula) with antecedent equation whose printed text is eqs */
  static Goal rewriteWith(Proof p, Goal g, org.key_project.prover.sequent.PosInOccurrence pio, String eqs) {
    de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
    org.key_project.prover.sequent.SequentFormula eqf = null; for (var a : g.sequent().antecedent().asList()) if (pr(p, (de.uka.ilkd.key.logic.JTerm) a.formula()).equals(eqs)) eqf = a;
    if (eqf == null) return null;
    var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("applyEq"); } }, pio, sv);
    for (var ap : apps) for (var inst : ap.findIfFormulaInstantiations(g.sequent(), sv))
      if (inst.assumesFormulaInstantiations() != null && inst.assumesFormulaInstantiations().head().getSequentFormula() == eqf) return g.apply(inst.tryToInstantiate(sv)).head();
    return null;
  }
  static void concatPerm(Proof p, KeYEnvironment<?> env, int steps) {
    var services = p.getServices(); var tb = services.getTermBuilder();
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    int nok = 0, nfail = 0;
    for (Goal g0 : todo) { if (!under(g0, selset())) continue;
      for (var sf : g0.sequent().succedent().asList()) {
        de.uka.ilkd.key.logic.JTerm t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
        if (!t.op().name().toString().equals("seqPerm")) continue;
        de.uka.ilkd.key.logic.JTerm S = t.sub(0), T = t.sub(1);
        if (!S.op().name().toString().equals("seqDef") || !T.op().name().toString().equals("seqDef")) { System.out.println("CONCAT notseqdef " + S.op().name() + " " + T.op().name()); continue; }
        String a = pr(p, S.sub(0)), b = pr(p, S.sub(1)), X = pr(p, S.sub(2)), Y = pr(p, T.sub(2));
        System.out.println("CONCAT cand " + g0.node().serialNr() + " a=" + a + " b=" + b + " Ta=" + pr(p, T.sub(0)) + " Tb=" + pr(p, T.sub(1)));
        if (!a.equals(pr(p, T.sub(0))) || !b.equals(pr(p, T.sub(1)))) continue;
        // parts: from -> list of (to, partS, partT)
        Map<String, List<de.uka.ilkd.key.logic.JTerm[]>> parts = new HashMap<>();
        for (var af : g0.sequent().antecedent().asList()) {
          de.uka.ilkd.key.logic.JTerm u = (de.uka.ilkd.key.logic.JTerm) af.formula();
          String on = u.op().name().toString();
          if (!(on.equals("seqPerm") || on.equals("equals")) || u.arity() != 2) continue;
          de.uka.ilkd.key.logic.JTerm P = u.sub(0), Q = u.sub(1);
          if (!P.op().name().toString().equals("seqDef") || !Q.op().name().toString().equals("seqDef")) continue;
          if (!pr(p, P.sub(2)).equals(X) || !pr(p, Q.sub(2)).equals(Y)) continue;
          String c = pr(p, P.sub(0)), d = pr(p, P.sub(1));
          if (!c.equals(pr(p, Q.sub(0))) || !d.equals(pr(p, Q.sub(1)))) continue;
          parts.computeIfAbsent(c, k -> new ArrayList<>()).add(new de.uka.ilkd.key.logic.JTerm[]{P, Q, P.sub(1)});
        }
        // DFS chain from a to b
        List<de.uka.ilkd.key.logic.JTerm[]> chain = new ArrayList<>();
        Map<String, de.uka.ilkd.key.logic.JTerm> starts = new LinkedHashMap<>();
        for (var lst : parts.values()) for (var x : lst) { starts.put(pr(p, x[0].sub(0)), x[0].sub(0)); }
        starts.put(b, S.sub(1));
        final de.uka.ilkd.key.logic.JTerm fS = S, fT = T;
        GAPMK = System.getenv("NOGAP") != null ? null : (from, to) -> {
          var v = fS.varsBoundHere(2).get(0);
          var P = tb.seqDef(v, from, to, fS.sub(2));
          var vq = fT.varsBoundHere(2).get(0);
          var Q = tb.seqDef(vq, from, to, fT.sub(2));
          return new de.uka.ilkd.key.logic.JTerm[]{P, Q, to, null};
        };
        if (!dfs2(p, a, S.sub(0), b, S.sub(1), parts, chain, new HashSet<>(), 0, starts) || chain.size() < 2) { System.out.println("CONCAT nochain " + g0.node().serialNr() + " parts=" + parts.keySet() + " a=" + a + " b=" + b); continue; }
        de.uka.ilkd.key.logic.JTerm cs = chain.get(chain.size() - 1)[0], ct = chain.get(chain.size() - 1)[1];
        for (int i = chain.size() - 2; i >= 0; i--) { cs = tb.seqConcat(chain.get(i)[0], cs); ct = tb.seqConcat(chain.get(i)[1], ct); }
        de.uka.ilkd.key.logic.JTerm e1 = tb.equals(S, cs), e2 = tb.equals(T, ct);
        Goal g = g0; boolean gapfail = false;
        for (var x : chain) if (x.length == 4) { System.out.println("CONCAT gap " + pr(p, x[0].sub(0)) + " .. " + pr(p, x[0].sub(1)));
          Goal gg = cutProve(p, env, g, tb.equals(x[0], x[1]), steps); if (gg == null) { gapfail = true; break; } g = gg; }
        if (gapfail) { nfail++; System.out.println("CONCAT gapfail " + g0.node().serialNr()); break; }
        g = chain.size() == 2 ? cutSplitProve(p, env, g, e1, chain.get(0)[2], steps) : cutProve(p, env, g, e1, steps);
        if (g == null) { nfail++; System.out.println("CONCAT e1fail " + g0.node().serialNr()); break; }
        Goal g2 = chain.size() == 2 ? cutSplitProve(p, env, g, e2, chain.get(0)[2], steps) : cutProve(p, env, g, e2, steps);
        if (g2 == null) { nfail++; System.out.println("CONCAT e2fail " + g0.node().serialNr()); break; }
        g = g2;
        // rewrite goal
        org.key_project.prover.sequent.SequentFormula pf = null; for (var x : g.sequent().succedent().asList()) if (x.formula().equals(t)) pf = x;
        Goal g3 = rewriteWith(p, g, new org.key_project.prover.sequent.PosInOccurrence(pf, org.key_project.logic.PosInTerm.getTopLevel().down(0), false), pr(p, e1));
        if (g3 == null) { nfail++; System.out.println("CONCAT rw1fail " + g0.node().serialNr()); break; }
        pf = null; for (var x : g3.sequent().succedent().asList()) if (x.formula().op().name().toString().equals("seqPerm") && pr(p, ((de.uka.ilkd.key.logic.JTerm) x.formula()).sub(0)).equals(pr(p, cs))) pf = x;
        Goal g4 = pf == null ? null : rewriteWith(p, g3, new org.key_project.prover.sequent.PosInOccurrence(pf, org.key_project.logic.PosInTerm.getTopLevel().down(1), false), pr(p, e2));
        if (g4 == null) { nfail++; System.out.println("CONCAT rw2fail " + g0.node().serialNr()); break; }
        // split
        java.util.ArrayDeque<Goal> wl = new java.util.ArrayDeque<>(); wl.add(g4);
        while (!wl.isEmpty()) { Goal h = wl.poll(); boolean did = false;
          for (var x : h.sequent().succedent().asList()) { String on = x.formula().op().name().toString();
            if (on.equals("seqPerm")) { var ap = findAt(h, p, "seqPermSplit", new org.key_project.prover.sequent.PosInOccurrence(x, org.key_project.logic.PosInTerm.getTopLevel(), false));
              if (ap != null) { for (Goal c : h.apply(ap)) wl.add(c); did = true; break; } }
            if (on.equals("and")) { var ap = findAt(h, p, "andRight", new org.key_project.prover.sequent.PosInOccurrence(x, org.key_project.logic.PosInTerm.getTopLevel(), false));
              if (ap != null) { for (Goal c : h.apply(ap)) wl.add(c); did = true; break; } } }
        }
        nok++; System.out.println("CONCAT ok " + g0.node().serialNr() + " parts " + chain.size());
        break;
      }
    }
    // andRight remaining
    andsplit(p, env, 40);
    System.out.println("CONCAT done ok=" + nok + " fail=" + nfail + " open " + p.openGoals().size());
  }
  static boolean dfs(Proof p, String cur, String b, Map<String, List<de.uka.ilkd.key.logic.JTerm[]>> parts, List<de.uka.ilkd.key.logic.JTerm[]> chain, Set<String> seen) {
    return dfs2(p, cur, null, b, null, parts, chain, seen, 0, null);
  }
  // gaps: allow at most maxGap gap edges; gapMk builds [P,Q,to] for (fromTerm,toTerm)
  static java.util.function.BiFunction<de.uka.ilkd.key.logic.JTerm, de.uka.ilkd.key.logic.JTerm, de.uka.ilkd.key.logic.JTerm[]> GAPMK = null;
  static boolean dfs2(Proof p, String cur, de.uka.ilkd.key.logic.JTerm curT, String b, de.uka.ilkd.key.logic.JTerm bT, Map<String, List<de.uka.ilkd.key.logic.JTerm[]>> parts, List<de.uka.ilkd.key.logic.JTerm[]> chain, Set<String> seen, int gaps, Map<String, de.uka.ilkd.key.logic.JTerm> starts) {
    if (cur.equals(b)) return true;
    if (!seen.add(cur)) return false;
    for (var x : parts.getOrDefault(cur, List.of())) { chain.add(x); if (dfs2(p, pr(p, x[2]), x[2], b, bT, parts, chain, seen, gaps, starts)) return true; chain.remove(chain.size() - 1); }
    if (GAPMK != null && gaps == 0 && curT != null && starts != null) {
      boolean lastGap = false;
      for (var e : starts.entrySet()) { if (e.getKey().equals(cur)) continue;
        var g = GAPMK.apply(curT, e.getValue()); if (g == null) continue; chain.add(g);
        if (dfs2(p, e.getKey(), e.getValue(), b, bT, parts, chain, seen, gaps + 1, starts)) return true; chain.remove(chain.size() - 1); }
    }
    seen.remove(cur);
    return false;
  }
  static void collectAnySeqDefs(de.uka.ilkd.key.logic.JTerm t, java.util.LinkedHashMap<String, de.uka.ilkd.key.logic.JTerm> out, Proof p) {
    if (t.op().name().toString().equals("seqDef") && t.freeVars().isEmpty() && !t.containsJavaBlockRecursive()) {
      de.uka.ilkd.key.logic.JTerm body = t.sub(2);
      if (System.getenv("DBGI") != null) System.out.println("ANYINT seen " + body.op().name() + " " + (body.arity() > 1 ? body.sub(1).sort().name() : "-"));
      if (body.op().name().toString().equals("select<any>") && body.sub(1).sort().name().toString().equals("int[]")) out.put(pr(p, t), t);
    }
    for (int i = 0; i < t.arity(); i++) collectAnySeqDefs(t.sub(i), out, p);
  }
  static void anyint(Proof p, KeYEnvironment<?> env, int steps) {
    var services = p.getServices(); var tb = services.getTermBuilder();
    var intSort = services.getTypeConverter().getIntegerLDT().targetSort();
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    int nok = 0, nfail = 0;
    for (Goal g0 : todo) { if (!under(g0, selset())) continue;
      java.util.LinkedHashMap<String, de.uka.ilkd.key.logic.JTerm> ds = new java.util.LinkedHashMap<>();
      for (var sf : g0.sequent()) collectAnySeqDefs((de.uka.ilkd.key.logic.JTerm) sf.formula(), ds, p);
      Goal g = g0;
      for (var t : ds.values()) {
        if (g == null) break;
        de.uka.ilkd.key.logic.JTerm body = t.sub(2);
        de.uka.ilkd.key.logic.JTerm ib = tb.select(intSort, body.sub(0), body.sub(1), body.sub(2));
        de.uka.ilkd.key.logic.JTerm t2 = tb.seqDef(t.varsBoundHere(2).get(0), t.sub(0), t.sub(1), ib);
        Goal u = cutProve(p, env, g, tb.equals(t, t2), steps);
        if (u == null) { nfail++; System.out.println("ANYINT fail " + g0.node().serialNr() + " " + pr(p, t)); g = null; for (Goal og : p.openGoals()) if (under(og, selset()) && og.node().serialNr() >= g0.node().serialNr() && false) g = og; break; }
        nok++; g = u;
      }
    }
    System.out.println("ANYINT done ok=" + nok + " fail=" + nfail + " open " + p.openGoals().size());
  }
  static void itesplit(Proof p, KeYEnvironment<?> env, int max) {
    int n = 0;
    for (int round = 0; round < max; round++) { boolean did = false;
      List<Goal> gl = new ArrayList<>(); for (Goal g : p.openGoals()) gl.add(g);
      for (Goal g : gl) { if (!under(g, selset())) continue;
        for (var sf : g.sequent().antecedent().asList()) {
          de.uka.ilkd.key.logic.JTerm t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
          if (!t.op().name().toString().equals("equals") || !(t.sub(0).op() instanceof de.uka.ilkd.key.logic.op.IfThenElse)) continue;
          if (!t.sub(1).toString().contains("selectSK")) continue;
          var ap = findAt(g, p, "ifthenelse_split", new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel().down(0), true));
          if (ap == null) continue;
          g.apply(ap); n++; did = true; break;
        }
      }
      if (!did) break;
    }
    System.out.println("ITESPLIT " + n + " open " + p.openGoals().size());
  }
  static void findNegEq(de.uka.ilkd.key.logic.JTerm t, org.key_project.logic.op.QuantifiableVariable v, List<de.uka.ilkd.key.logic.JTerm> out) {
    if (t.op() == de.uka.ilkd.key.logic.op.Junctor.NOT && t.sub(0).op() == de.uka.ilkd.key.logic.op.Equality.EQUALS) {
      de.uka.ilkd.key.logic.JTerm e = t.sub(0);
      for (int k = 0; k < 2; k++) if (e.sub(k).op() == v && e.sub(1 - k).freeVars().isEmpty()) out.add(e.sub(1 - k));
    }
    if (t.op() == de.uka.ilkd.key.logic.op.Junctor.OR) for (int i = 0; i < t.arity(); i++) findNegEq(t.sub(i), v, out);
  }
  static void eqinst(Proof p, KeYEnvironment<?> env, int steps) {
    var services = p.getServices(); int n = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g0 : todo) { if (!under(g0, selset())) continue; Goal g = g0;
      for (int round = 0; round < 6 && g != null; round++) { boolean did = false;
        for (var sf : g.sequent().antecedent().asList()) {
          de.uka.ilkd.key.logic.JTerm t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
          if (t.op() != de.uka.ilkd.key.logic.op.Quantifier.ALL) continue;
          var v = t.varsBoundHere(0).get(0);
          List<de.uka.ilkd.key.logic.JTerm> cs = new ArrayList<>(); findNegEq(t.sub(0), v, cs);
          if (cs.isEmpty()) continue;
          var pio = new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), true);
          de.uka.ilkd.key.java.Services sv = services.getOverlay(g.getLocalNamespaces());
          var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("allLeftHide"); } }, pio, sv);
          if (apps.isEmpty()) continue;
          var ap = apps.head();
          var tsv = (Object) null; org.key_project.logic.op.sv.SchemaVariable tsv2 = null; for (var x : ap.uninstantiatedVars()) if (x.name().toString().equals("t")) tsv2 = x;
          if (tsv2 == null) continue;
          var ap2 = ap.addCheckedInstantiation(tsv2, cs.get(0), sv, true);
          var r = g.apply(ap2); g = r.head(); n++; did = true; break;
        }
        if (!did) break;
      }
    }
    System.out.println("EQINST " + n + " open " + p.openGoals().size());
  }
  static void collectGround(de.uka.ilkd.key.logic.JTerm t, Map<String, de.uka.ilkd.key.logic.JTerm> out, Proof p, Set<String> want) {
    if (t.freeVars().isEmpty() && t.sort().name().toString().equals("int")) { String k = pr(p, t); if (want.contains(k)) out.putIfAbsent(k, t); }
    for (int i = 0; i < t.arity(); i++) collectGround(t.sub(i), out, p, want);
  }
  static void uinst(Proof p, KeYEnvironment<?> env, String arg) {
    var services = p.getServices(); int n = 0;
    Set<String> want = new LinkedHashSet<>(Arrays.asList(arg.split(";")));
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g0 : todo) { if (!under(g0, selset())) continue; Goal g = g0;
      Map<String, de.uka.ilkd.key.logic.JTerm> gt = new LinkedHashMap<>();
      for (var sf : g.sequent()) collectGround((de.uka.ilkd.key.logic.JTerm) sf.formula(), gt, p, want);
      System.out.println("UINST " + g0.node().serialNr() + " found " + gt.keySet());
      List<de.uka.ilkd.key.logic.JTerm> qs = new ArrayList<>();
      for (var sf : g.sequent().antecedent().asList()) { var t = (de.uka.ilkd.key.logic.JTerm) sf.formula(); if (t.op() == de.uka.ilkd.key.logic.op.Quantifier.ALL && t.varsBoundHere(0).get(0).sort().name().toString().equals("int")) qs.add(t); }
      for (var q : qs) for (var ct : gt.values()) {
        org.key_project.prover.sequent.SequentFormula sf = null; for (var x : g.sequent().antecedent().asList()) if (x.formula() == q) sf = x;
        if (sf == null) continue;
        var pio = new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), true);
        de.uka.ilkd.key.java.Services sv = services.getOverlay(g.getLocalNamespaces());
        var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("allLeft"); } }, pio, sv);
        if (apps.isEmpty()) continue; var ap = apps.head();
        org.key_project.logic.op.sv.SchemaVariable tsv2 = null; for (var x : ap.uninstantiatedVars()) if (x.name().toString().equals("t")) tsv2 = x;
        if (tsv2 == null) continue;
        try { g = g.apply(ap.addCheckedInstantiation(tsv2, ct, sv, true)).head(); n++; } catch (Throwable ex) { }
      }
    }
    System.out.println("UINST " + n + " open " + p.openGoals().size());
  }
  static void pruneTo(Proof p, String rule) {
    Set<Node> targets = new LinkedHashSet<>();
    for (Goal g : p.openGoals()) { if (!under(g, selset())) continue; Node n = g.node().parent();
      while (n != null && !(n.getAppliedRuleApp() != null && n.getAppliedRuleApp().rule().name().toString().equals(rule))) n = n.parent();
      if (n != null) targets.add(n); }
    // keep only topmost
    int k = 0;
    for (Node t : targets) { boolean anc = false; Node m = t.parent(); while (m != null) { if (targets.contains(m)) { anc = true; break; } m = m.parent(); } if (anc) continue;
      p.pruneProof(t); k++; }
    System.out.println("PRUNETO " + rule + " " + k + " open " + p.openGoals().size());
  }
  static String tdiff(de.uka.ilkd.key.logic.JTerm a, de.uka.ilkd.key.logic.JTerm b) {
    if (a.op() != b.op()) return "op " + a.op().name() + "(" + a.op().getClass().getSimpleName() + "@" + System.identityHashCode(a.op()) + ") vs " + b.op().name() + "(" + b.op().getClass().getSimpleName() + "@" + System.identityHashCode(b.op()) + ")";
    if (a.arity() != b.arity()) return "arity";
    if (!a.boundVars().equals(b.boundVars())) { if (a.boundVars().size() != b.boundVars().size()) return "bv size"; }
    if (!a.getLabels().equals(b.getLabels())) return "labels " + a.getLabels() + " vs " + b.getLabels();
    for (int i = 0; i < a.arity(); i++) { String r = tdiff(a.sub(i), b.sub(i)); if (r != null) return "sub" + i + "/" + r; }
    return null;
  }

  // O<steps>: alpha-unify binder terms (seqDef etc.) that print identically but are different objects
  // (KeY compares bound variables by identity). For each such pair cut "x = canonical" (built from the
  // existing term objects), prove the show branch by auto within <steps>, keep the use branch.
  static void collBinder(de.uka.ilkd.key.logic.JTerm t, Proof p, java.util.LinkedHashMap<String, List<de.uka.ilkd.key.logic.JTerm>> m) {
    for (int i = 0; i < t.arity(); i++) collBinder(t.sub(i), p, m);
    boolean bnd = false; for (int i = 0; i < t.arity(); i++) if (!t.varsBoundHere(i).isEmpty()) bnd = true;
    if (!bnd || t.sort() == de.uka.ilkd.key.ldt.JavaDLTheory.FORMULA || !t.freeVars().isEmpty()) return;
    String k = pr(p, t); var l = m.computeIfAbsent(k, z -> new ArrayList<>());
    for (var x : l) if (x.equals(t)) return; l.add(t);
  }

  static de.uka.ilkd.key.logic.JTerm AVOID = null;
  static org.key_project.logic.PosInTerm findSub(de.uka.ilkd.key.logic.JTerm t, de.uka.ilkd.key.logic.JTerm x, org.key_project.logic.PosInTerm pt) {
    if (same(t, x) && (AVOID == null || !t.equals(AVOID))) return pt;
    for (int i = 0; i < t.arity(); i++) { var r = findSub(t.sub(i), x, pt.down(i)); if (r != null) return r; }
    return null;
  }
  static Goal rewriteAll(Proof p, Goal g, de.uka.ilkd.key.logic.JTerm eq, de.uka.ilkd.key.logic.JTerm x) {
    int n = 0;
    for (int it = 0; it < 300; it++) {
      org.key_project.prover.sequent.SequentFormula eqf = null; for (var a : g.sequent().antecedent().asList()) if (a.formula().equals(eq)) eqf = a;
      if (eqf == null) for (var a : g.sequent().antecedent().asList()) if (same((de.uka.ilkd.key.logic.JTerm) a.formula(), eq)) { eqf = a; }
      if (eqf == null) { System.out.println("REWALL noeq it=" + it + " nAnte=" + g.sequent().antecedent().size()); for (var a : g.sequent().antecedent().asList()) if (pr(p, (de.uka.ilkd.key.logic.JTerm) a.formula()).equals(pr(p, eq))) System.out.println("REWALL noeq printed-match tdiff=" + tdiff((de.uka.ilkd.key.logic.JTerm) a.formula(), eq)); return g; }
      org.key_project.prover.sequent.PosInOccurrence pio = null; AVOID = ((de.uka.ilkd.key.logic.JTerm) eqf.formula()).sub(1);
      for (boolean ante : new boolean[]{true, false}) { if (pio != null) break;
        for (var sf : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) { if (sf == eqf) continue;
          var pt = findSub((de.uka.ilkd.key.logic.JTerm) sf.formula(), x, org.key_project.logic.PosInTerm.getTopLevel());
          if (pt != null) { pio = new org.key_project.prover.sequent.PosInOccurrence(sf, pt, ante); break; } } }
      if (pio == null) break;
      de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces()); boolean done = false;
      for (String tn : new String[]{"applyEq", "applyEqRigid"}) {
        var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv);
        for (var ap : apps) { for (var inst : ap.findIfFormulaInstantiations(g.sequent(), sv))
          if (inst.assumesFormulaInstantiations() != null && inst.assumesFormulaInstantiations().head().getSequentFormula() == eqf) { var r = inst.tryToInstantiate(sv); if (r != null) { g = g.apply(r).head(); done = true; break; } }
          if (done) break; }
        if (done) break; }
      if (!done) { System.out.println("REWALL noapp at " + pio.posInTerm()); break; }
      n++;
    }
    System.out.println("REWALL " + n);
    return g;
  }

  // L: for a succedent equation a = b (non-formula) find a chain of antecedent equations linking a to b
  // (terms compared with equals) and rewrite a along it with applyEq/applyEqReverse; then close with eqClose.
  static Goal applyAtWith(Proof p, Goal g, org.key_project.prover.sequent.PosInOccurrence pio, String tn, org.key_project.prover.sequent.SequentFormula eqf) {
    de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
    var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv);
    for (var ap : apps) for (var inst : ap.findIfFormulaInstantiations(g.sequent(), sv))
      if (inst.assumesFormulaInstantiations() != null && inst.assumesFormulaInstantiations().head().getSequentFormula() == eqf) { var r = inst.tryToInstantiate(sv); if (r != null) return g.apply(r).head(); }
    return null;
  }
  static void eqchain(Proof p, KeYEnvironment<?> env) {
    int ok = 0, fail = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g0 : todo) { if (!under(g0, selset())) continue; Goal g = g0; boolean done = false;
      List<org.key_project.prover.sequent.SequentFormula> eqs = new ArrayList<>();
      for (var a : g.sequent().antecedent().asList()) { var t = (de.uka.ilkd.key.logic.JTerm) a.formula(); if (t.op() == de.uka.ilkd.key.logic.op.Equality.EQUALS && t.sub(0).sort() != de.uka.ilkd.key.ldt.JavaDLTheory.FORMULA) eqs.add(a); }
      for (var sf : g.sequent().succedent().asList()) { var t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
        if (t.op() != de.uka.ilkd.key.logic.op.Equality.EQUALS || t.sub(0).sort() == de.uka.ilkd.key.ldt.JavaDLTheory.FORMULA) continue;
        if (t.sub(0).varsBoundHere(0).isEmpty() && t.sub(0).arity() == 0) continue;
        var a0 = t.sub(0); var b0 = t.sub(1);
        // BFS
        List<de.uka.ilkd.key.logic.JTerm> nodes = new ArrayList<>(); Map<Integer, int[]> prev = new HashMap<>(); nodes.add(a0); int found = -1;
        for (int qi = 0; qi < nodes.size() && found < 0 && nodes.size() < 500; qi++) { var cur = nodes.get(qi);
          for (int ei = 0; ei < eqs.size(); ei++) { var e = (de.uka.ilkd.key.logic.JTerm) eqs.get(ei).formula();
            for (int dir = 0; dir < 2; dir++) { var from = e.sub(dir); var to = e.sub(1 - dir); if (!same(from, cur)) continue;
              boolean seen = false; for (var x : nodes) if (same(x, to)) seen = true; if (seen) continue;
              nodes.add(to); prev.put(nodes.size() - 1, new int[]{qi, ei, dir}); if (same(to, b0)) { found = nodes.size() - 1; break; } }
            if (found >= 0) break; } }
        int modRen = 0; for (var e : eqs) for (int dir = 0; dir < 2; dir++) { var x = ((de.uka.ilkd.key.logic.JTerm) e.formula()).sub(dir); if (!x.equals(a0) && !x.equals(b0) && (x.equalsModProperty(a0, de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY) || x.equalsModProperty(b0, de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY))) modRen++; }
        for (var e : eqs) for (int dir = 0; dir < 2; dir++) { var x = ((de.uka.ilkd.key.logic.JTerm) e.formula()).sub(dir); for (var nd : new de.uka.ilkd.key.logic.JTerm[]{a0, b0}) if (!x.equals(nd) && pr(p, x).equals(pr(p, nd))) System.out.println("EQCHAIN tdiff " + tdiff(x, nd) + " | " + tdiff(nd, x)); }
        for (var nd : nodes) for (var e : eqs) for (int dir = 0; dir < 2; dir++) { var x = ((de.uka.ilkd.key.logic.JTerm) e.formula()).sub(dir); if (!x.equals(nd) && pr(p, x).equals(pr(p, nd))) System.out.println("EQCHAIN ndiff " + tdiff(x, nd)); }
        System.out.println("EQCHAIN " + g0.node().serialNr() + " found=" + (found >= 0) + " reach=" + nodes.size() + " modRenOnly=" + modRen + " :: " + pr(p, t).substring(0, Math.min(160, pr(p, t).length())));
        if (found < 0) continue;
        List<int[]> path = new ArrayList<>(); for (int k = found; k != 0; k = prev.get(k)[0]) path.add(0, prev.get(k));
        Goal h = g; var cursf = sf; boolean bad = false;
        for (var st : path) { var pio = new org.key_project.prover.sequent.PosInOccurrence(cursf, org.key_project.logic.PosInTerm.getTopLevel().down(0), false);
          Goal h2 = applyAtWith(p, h, pio, st[2] == 0 ? "applyEq" : "applyEqReverse", eqs.get(st[1]));
          if (h2 == null && st[2] == 0) h2 = applyAtWith(p, h, pio, "applyEqRigid", eqs.get(st[1]));
          if (h2 == null) { System.out.println("EQCHAIN noapp " + (st[2] == 0 ? "applyEq" : "applyEqReverse")); bad = true; break; }
          h = h2; cursf = null; for (var x : h.sequent().succedent().asList()) { var xt = (de.uka.ilkd.key.logic.JTerm) x.formula(); if (xt.op() == de.uka.ilkd.key.logic.op.Equality.EQUALS && same(xt.sub(1), b0)) cursf = x; }
          if (cursf == null) { bad = true; System.out.println("EQCHAIN lost formula"); break; } }
        if (bad) break;
        var pio = new org.key_project.prover.sequent.PosInOccurrence(cursf, org.key_project.logic.PosInTerm.getTopLevel(), false);
        var cl = findAt(h, p, "eqClose", pio); if (cl != null) { h = h.apply(cl).head(); }
        System.out.println("EQCHAIN applied " + path.size() + " eqClose=" + (cl != null)); ok++; done = true; break;
      }
      if (!done) fail++;
    }
    System.out.println("EQCHAIN ok=" + ok + " fail=" + fail + " open " + p.openGoals().size());
  }

  // o<steps>: for each succedent formula a ~ b (equation or seqPerm) descend while both sides have the same
  // binder-free operator and exactly one differing argument; cut "x = y" for the differing pair, prove it by
  // auto within <steps>, rewrite x to y everywhere.
  static boolean same(de.uka.ilkd.key.logic.JTerm a, de.uka.ilkd.key.logic.JTerm b) { return a.equals(b) || a.equalsModProperty(b, de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY); }
  static de.uka.ilkd.key.logic.JTerm[] diffPair(de.uka.ilkd.key.logic.JTerm a, de.uka.ilkd.key.logic.JTerm b) {
    if (a.equals(b)) return null;
    boolean bnd = false; for (int i = 0; i < a.arity(); i++) if (!a.varsBoundHere(i).isEmpty()) bnd = true;
    if (a.op() != b.op() || a.arity() != b.arity() || bnd || a.arity() == 0) return new de.uka.ilkd.key.logic.JTerm[]{a, b};
    int k = -1; for (int i = 0; i < a.arity(); i++) if (!a.sub(i).equals(b.sub(i))) { if (k >= 0) return new de.uka.ilkd.key.logic.JTerm[]{a, b}; k = i; }
    return diffPair(a.sub(k), b.sub(k));
  }
  static void unifyGoal(Proof p, KeYEnvironment<?> env, int steps) {
    var tb = p.getServices().getTermBuilder(); int ok = 0, fail = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g0 : todo) { if (!under(g0, selset())) continue; Goal g = g0;
      for (var sf : g0.sequent().succedent().asList()) { var t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
        if (!(t.op().name().toString().equals("seqPerm") || (t.op() == de.uka.ilkd.key.logic.op.Equality.EQUALS && t.sub(0).sort() != de.uka.ilkd.key.ldt.JavaDLTheory.FORMULA))) continue;
        if (t.sub(0).arity() == 0 || t.sub(1).arity() == 0) continue;
        var pr2 = diffPair(t.sub(0), t.sub(1)); if (pr2 == null) continue;
        if (pr2[0].sort() == de.uka.ilkd.key.ldt.JavaDLTheory.FORMULA) continue;
        boolean bnd = false; for (int i = 0; i < pr2[0].arity(); i++) if (!pr2[0].varsBoundHere(i).isEmpty()) bnd = true; if (!bnd) continue;
        Node cn = g.node(); var eq = tb.equals(pr2[0], pr2[1]); Goal u = cutProve(p, env, g, eq, steps);
        if (u != null) { ok++; g = rewriteAll(p, u, eq, pr2[0]); System.out.println("UNIFYG ok " + g0.node().serialNr() + " " + pr(p, eq).substring(0, Math.min(200, pr(p, eq).length()))); }
        else { fail++; g = null; for (Goal og : p.openGoals()) if (og.node() == cn) g = og; System.out.println("UNIFYG fail " + g0.node().serialNr() + " " + pr(p, eq).substring(0, Math.min(200, pr(p, eq).length()))); }
        if (g == null) break;
      }
    }
    System.out.println("UNIFYG ok=" + ok + " fail=" + fail + " open " + p.openGoals().size());
  }

  static void collAll(de.uka.ilkd.key.logic.JTerm t, Proof p, java.util.LinkedHashMap<String, List<de.uka.ilkd.key.logic.JTerm>> m, String re) {
    for (int i = 0; i < t.arity(); i++) collAll(t.sub(i), p, m, re);
    String k = pr(p, t); if (!k.matches(re)) return; var l = m.computeIfAbsent(k, z -> new ArrayList<>());
    for (var x : l) if (x.equals(t)) return; l.add(t);
  }
  static void unify(Proof p, KeYEnvironment<?> env, int steps) {
    var tb = p.getServices().getTermBuilder(); int ok = 0, fail = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g0 : todo) { if (!under(g0, selset())) continue; Goal g = g0;
      java.util.LinkedHashMap<String, List<de.uka.ilkd.key.logic.JTerm>> m = new java.util.LinkedHashMap<>();
      for (var sf : g.sequent()) collBinder((de.uka.ilkd.key.logic.JTerm) sf.formula(), p, m);
      for (var e : m.entrySet()) { var l = e.getValue(); if (l.size() < 2) continue;
        for (int i = 1; i < l.size() && g != null; i++) {
          Node cn = g.node(); Goal u = cutProve(p, env, g, tb.equals(l.get(i), l.get(0)), steps);
          if (u != null) { ok++; System.out.println("UNIFY pair " + g0.node().serialNr() + " " + e.getKey().substring(0, Math.min(120, e.getKey().length()))); g = rewriteAll(p, u, tb.equals(l.get(i), l.get(0)), l.get(i)); } else { fail++; g = null; for (Goal og : p.openGoals()) if (og.node() == cn) g = og; System.out.println("UNIFY fail " + g0.node().serialNr() + " " + e.getKey().substring(0, Math.min(150, e.getKey().length()))); }
        }
        if (g == null) break; }
    }
    System.out.println("UNIFY ok=" + ok + " fail=" + fail + " open " + p.openGoals().size());
  }
  static void refl(Proof p) {
    int n = 0, m = 0;
    for (Goal g : p.openGoals()) { if (!under(g, selset())) continue;
      for (var sf : g.sequent().succedent().asList()) { var t = (de.uka.ilkd.key.logic.JTerm) sf.formula();
        if (!t.op().name().toString().equals("seqPerm")) continue;
        if (!pr(p, t.sub(0)).equals(pr(p, t.sub(1)))) continue;
        if (m == 0) { var tb = p.getServices().getTermBuilder();
          for (int variant = 0; variant < 3; variant++) {
          de.uka.ilkd.key.logic.JTerm f = variant == 0 ? p.getServices().getTermFactory().createTerm(t.op(), t.sub(0), t.sub(0)) : variant == 1 ? t : p.getServices().getTermFactory().createTerm(t.op(), t.sub(1), t.sub(1));
          System.out.println("REFL test build " + variant);
          de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
          var app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
          var a2 = app.addCheckedInstantiation(app.uninstantiatedVars().iterator().next(), f, p.getServices(), true);
          Node cn = g.node(); var res = g.apply(a2); System.out.println("REFL test goals " + res.size());
          for (Goal c : res) for (var x : c.sequent().succedent().asList()) if (x.formula().op() == t.op()) System.out.println("REFL test succ seqPerm same=" + (x.formula() == f) + " eq=" + x.formula().equals(f));
          for (Goal c : res) for (var x : c.sequent().succedent().asList()) if (x.formula() == f || x.formula().equals(f)) {
            var ap = findAt(c, p, "seqPermRefl", new org.key_project.prover.sequent.PosInOccurrence(x, org.key_project.logic.PosInTerm.getTopLevel(), false));
            System.out.println("REFL test variant " + variant + " app=" + (ap != null) + " same=" + (x.formula() == f));
          }
          p.pruneProof(cn); }
        }
        m++; System.out.println("REFL diff " + g.node().serialNr() + " " + tdiff(t.sub(0), t.sub(1)) + " bv0=" + System.identityHashCode(t.sub(0).varsBoundHere(2).get(0)) + " bv1=" + System.identityHashCode(t.sub(1).varsBoundHere(2).get(0)) + " fv0=" + t.sub(0).freeVars() + " fv1=" + t.sub(1).freeVars() + " modRen=" + t.sub(0).equalsModProperty(t.sub(1), de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY));
      } }
    System.out.println("REFL cand " + m + " active=" + (p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("seqPermRefl")) != null));
    for (Goal g : p.openGoals()) { var tc = g.ruleAppIndex().tacletIndex(); boolean found = false; for (var a : tc.allNoPosTacletApps()) if (a.taclet().name().toString().equals("seqPermRefl")) found = true; System.out.println("REFL inIndex(noPos)=" + found); break; }
  }
  static void kcut(Proof p, KeYEnvironment<?> env, String arg) {
    String[] q = arg.split("@@", 2); boolean nouse = q[0].startsWith("!"); String st0 = nouse ? q[0].substring(1) : q[0]; KEEP = null;
    if (st0.contains("~")) { KEEP = java.util.regex.Pattern.compile(st0.substring(st0.indexOf('~') + 1)); st0 = st0.substring(0, st0.indexOf('~')); }
    int steps = Integer.parseInt(st0); String fs = q[1];
    int ok = 0, fail = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g : todo) { if (!under(g, selset())) continue;
      try {
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        de.uka.ilkd.key.logic.JTerm f = parseIn(p, g, fs);
        Goal u = cutProve(p, env, g, f, steps);
        if (u == null) { fail++; System.out.println("KCUT fail " + g.node().serialNr()); continue; }
        ok++;
        if (!nouse) { p.getSettings().getStrategySettings().setMaxSteps(steps);
        env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(u)); }
      } catch (Throwable ex) { fail++; System.out.println("KCUT err " + g.node().serialNr() + " " + ex); }
    }
    KEEP = null; System.out.println("KCUT done ok=" + ok + " fail=" + fail + " open " + p.openGoals().size());
  }
  static de.uka.ilkd.key.logic.JTerm parseIn(Proof p, Goal g, String fs) {
    var ns = p.getServices().getNamespaces().copy(); ns.add(g.getLocalNamespaces());
    for (var f : g.node().getLocalFunctions()) ns.functions().add(f);
    for (var v : g.node().getLocalProgVars()) ns.programVariables().add(v);
    return new de.uka.ilkd.key.nparser.KeyIO(p.getServices(), ns).parseExpression(fs);
  }
  static void ksplit(Proof p, KeYEnvironment<?> env, String arg) {
    String[] q = arg.split("@@", 2); int steps = Integer.parseInt(q[0]); String fs = q[1];
    int n = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g : todo) { if (!under(g, selset())) continue;
      try {
        de.uka.ilkd.key.logic.JTerm f = parseIn(p, g, fs);
        de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
        var app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
        var a2 = app.addCheckedInstantiation(app.uninstantiatedVars().iterator().next(), f, p.getServices(), true);
        var res = g.apply(a2); n++;
        p.getSettings().getStrategySettings().setMaxSteps(steps);
        for (Goal c : res) env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(c));
      } catch (Throwable ex) { System.out.println("KSPLIT err " + g.node().serialNr() + " " + ex); }
    }
    System.out.println("KSPLIT " + n + " open " + p.openGoals().size());
  }
  static void collOps(de.uka.ilkd.key.logic.JTerm t, Map<String, Set<String>> m) {
    if (t.arity() == 0 || t.op().name().toString().contains("::")) m.computeIfAbsent(t.op().name().toString(), k -> new TreeSet<>()).add(t.op().getClass().getSimpleName() + "@" + System.identityHashCode(t.op()) + ":" + t.sort().name());
    for (int i = 0; i < t.arity(); i++) collOps(t.sub(i), m);
  }
  static void vdiag(Proof p) {
    for (Goal g : p.openGoals()) { if (!under(g, selset())) continue;
      Map<String, Set<String>> m = new TreeMap<>(); for (var sf : g.sequent()) collOps((de.uka.ilkd.key.logic.JTerm) sf.formula(), m);
      for (var e : m.entrySet()) if (e.getValue().size() > 1) System.out.println("VDIAG " + g.node().serialNr() + " " + e.getKey() + " " + e.getValue());
      System.out.println("VDIAG " + g.node().serialNr() + " automatic=" + g.isAutomatic());
    }
  }
  // G<taclet>@@<assumesRegex>@@sv=val;sv=val  (variable SVs first get fresh LogicVariables named val; other SVs parsed)
  static void gapply(Proof p, KeYEnvironment<?> env, String arg) {
    String[] q = arg.split("@@", 3); String tn = q[0]; String are = q[1]; String spec = q.length > 2 ? q[2] : "";
    int n = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g : todo) { if (!under(g, selset())) continue;
      try {
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        var apps = g.ruleAppIndex().getNoFindTaclet(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, sv);
        if (apps.isEmpty()) { System.out.println("GAPPLY notaclet " + g.node().serialNr()); continue; }
        de.uka.ilkd.key.rule.TacletApp ap = apps.head();
        var ns = p.getServices().getNamespaces().copy(); ns.add(g.getLocalNamespaces());
        for (var f : g.node().getLocalFunctions()) ns.functions().add(f);
        Map<String,String> sp = new LinkedHashMap<>(); for (String kv : spec.split(";")) { if (kv.isBlank()) continue; int e = kv.indexOf('='); sp.put(kv.substring(0, e).trim(), kv.substring(e + 1).trim()); }
        // variable SVs
        for (var x : ap.uninstantiatedVars()) { String nm = x.name().toString(); if (!sp.containsKey(nm)) continue;
          if (x instanceof de.uka.ilkd.key.logic.op.VariableSV) {
            var lv = new de.uka.ilkd.key.logic.op.LogicVariable(new org.key_project.logic.Name(sp.get(nm)), x.sort());
            ns.variables().add(lv);
            ap = ap.addCheckedInstantiation(x, p.getServices().getTermBuilder().var(lv), sv, true);
          } }
        for (var x : ap.uninstantiatedVars()) { String nm = x.name().toString(); if (!sp.containsKey(nm)) continue;
          if (x instanceof de.uka.ilkd.key.logic.op.VariableSV) continue;
          de.uka.ilkd.key.logic.JTerm t = new de.uka.ilkd.key.nparser.KeyIO(p.getServices(), ns).parseExpression(sp.get(nm));
          ap = ap.addCheckedInstantiation(x, t, sv, true); }
        var cands = ap.findIfFormulaInstantiations(g.sequent(), sv);
        de.uka.ilkd.key.rule.TacletApp chosen = null; var pat = java.util.regex.Pattern.compile(are);
        for (var c : cands) { var ifs = c.assumesFormulaInstantiations(); if (ifs == null) continue; String txt = pr(p, (de.uka.ilkd.key.logic.JTerm) ifs.head().getSequentFormula().formula());
          if (pat.matcher(txt).find()) { chosen = c; break; } }
        if (chosen == null) { System.out.println("GAPPLY noassumes " + g.node().serialNr() + " cands=" + cands.size()); continue; }
        chosen = chosen.tryToInstantiate(sv);
        g.apply(chosen); n++;
      } catch (Throwable ex) { System.out.println("GAPPLY err " + g.node().serialNr() + " " + ex); }
    }
    System.out.println("GAPPLY " + tn + " " + n + " open " + p.openGoals().size());
  }
  // T<regex>@@<term>[@@<term2>...]: allLeft on antecedent foralls whose printout matches regex; successive terms instantiate nested quantifiers
  static void tinst(Proof p, KeYEnvironment<?> env, String arg) {
    String[] q = arg.split("@@"); var pat = java.util.regex.Pattern.compile(q[0]); int n = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g0 : todo) { if (!under(g0, selset())) continue; Goal g = g0;
      org.key_project.prover.sequent.SequentFormula sf = null;
      for (var x : g.sequent().antecedent().asList()) { var t = (de.uka.ilkd.key.logic.JTerm) x.formula(); if (t.op() == de.uka.ilkd.key.logic.op.Quantifier.ALL && pat.matcher(pr(p, t)).find()) { sf = x; break; } }
      if (sf == null) { System.out.println("TINST nomatch " + g.node().serialNr()); if (System.getenv("TDBG") != null) for (var x : g.sequent().antecedent().asList()) { String z = pr(p, (de.uka.ilkd.key.logic.JTerm) x.formula()); if (z.startsWith("\\forall") && z.contains(System.getenv("TDBG"))) System.out.println("   TD " + z.substring(0, Math.min(400, z.length()))); } continue; }
      try {
        { de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
          List<String> tqs = new ArrayList<>();
          if (q[1].contains("%*")) { var m0 = java.util.regex.Pattern.compile("%\\*([A-Za-z]+)_").matcher(q[1]); m0.find(); String nm = m0.group(1);
            StringBuilder sb = new StringBuilder(); for (var f : g.sequent().asList()) sb.append(pr(p, (de.uka.ilkd.key.logic.JTerm) f.formula())).append(" ;; ");
            var mm = java.util.regex.Pattern.compile("\\b" + nm + "_(\\d+)\\b").matcher(sb); Set<String> ids = new LinkedHashSet<>(); while (mm.find()) ids.add(mm.group(1));
            for (String id : ids) tqs.add(q[1].replace("%*" + nm + "_", nm + "_" + id)); }
          else { String tq = skres(p, g, q[1]); if (tq == null) { System.out.println("TINST nosk " + g.node().serialNr()); continue; } tqs.add(tq); }
          for (String tq : tqs) {
          de.uka.ilkd.key.logic.JTerm ct = parseIn(p, g, tq);
          var pio = new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), true);
          var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("allLeft"); } }, pio, sv);
          if (apps.isEmpty()) { System.out.println("TINST noapp " + g.node().serialNr()); continue; }
          var ap = apps.head(); org.key_project.logic.op.sv.SchemaVariable tsv = null; for (var x : ap.uninstantiatedVars()) if (x.name().toString().equals("t")) tsv = x;
          g = g.apply(ap.addCheckedInstantiation(tsv, ct, sv, true)).head(); n++;
          sf = null; for (var x : g.sequent().antecedent().asList()) { var t = (de.uka.ilkd.key.logic.JTerm) x.formula(); if (t.op() == de.uka.ilkd.key.logic.op.Quantifier.ALL && pat.matcher(pr(p, t)).find()) { sf = x; break; } } if (sf == null) break; } }
      } catch (Throwable ex) { System.out.println("TINST err " + g0.node().serialNr() + " " + ex); }
    }
    System.out.println("TINST " + n + " open " + p.openGoals().size());
  }
  // H<taclet>@@<regex>: apply find-taclet at top level of first antecedent formula (or succedent if regex starts with S:) matching regex
  // U[S:]formulaRegex@@subtermRegex[@@stepRegex]: Use Dependency Contract at first (BFS) matching subterm; step = first candidate step whose subterm text matches stepRegex
  static void udep(Proof p, KeYEnvironment<?> env, String arg) {
    String[] q = arg.split("@@", 3); String re = q[0]; boolean ante = true; if (re.startsWith("S:")) { ante = false; re = re.substring(2); }
    var subPat = java.util.regex.Pattern.compile(q[1]); var stepPat = q.length > 2 ? java.util.regex.Pattern.compile(q[2]) : null;
    var pat = java.util.regex.Pattern.compile(re); int n = 0; var R = de.uka.ilkd.key.rule.UseDependencyContractRule.INSTANCE;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g : todo) { if (!under(g, selset())) continue;
      try { de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces()); boolean done = false;
        for (var sf : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) { if (done) break;
          if (!pat.matcher(pr(p, (de.uka.ilkd.key.logic.JTerm) sf.formula())).find()) continue;
          java.util.ArrayDeque<org.key_project.logic.PosInTerm> qq = new java.util.ArrayDeque<>(); qq.add(org.key_project.logic.PosInTerm.getTopLevel());
          while (!qq.isEmpty() && !done) { var pt = qq.poll(); var tt = (de.uka.ilkd.key.logic.JTerm) pt.getSubTerm(sf.formula()); for (int i = 0; i < tt.arity(); i++) qq.add(pt.down(i));
            if (!subPat.matcher(pr(p, tt)).find()) continue;
            var pio = new org.key_project.prover.sequent.PosInOccurrence(sf, pt, ante);
            if (System.getenv("HDBG") != null) System.out.println("  UDEP cand " + R.isApplicable(g, pio) + " " + pr(p, tt).substring(0, Math.min(150, pr(p, tt).length())));
            if (!R.isApplicable(g, pio)) continue;
            var app = R.createApp(pio, sv);
            var steps = de.uka.ilkd.key.rule.UseDependencyContractRule.getSteps(app.getHeapContext(), pio, g.sequent(), sv);
            org.key_project.prover.sequent.PosInOccurrence st = null;
            for (var c : steps) { String txt = pr(p, (de.uka.ilkd.key.logic.JTerm) c.subTerm()); if (System.getenv("HDBG") != null) System.out.println("  UDEP step " + txt.substring(0, Math.min(200, txt.length())));
              if (stepPat == null || stepPat.matcher(txt).find()) { st = c; break; } }
            if (st == null) continue;
            app = app.setStep(st); app = app.tryToInstantiateContract(sv);
            if (app == null || !app.complete()) { System.out.println("UDEP incomplete " + g.node().serialNr()); continue; }
            g.apply(app); n++; done = true; }
        }
        if (!done) System.out.println("UDEP nomatch " + g.node().serialNr());
      } catch (Throwable ex) { System.out.println("UDEP err " + g.node().serialNr() + " " + ex); }
    }
    System.out.println("UDEP " + n + " open " + p.openGoals().size());
  }
  static void happly(Proof p, KeYEnvironment<?> env, String arg) {
    String[] q = arg.split("@@", 3); String tn = q[0]; String re = q[1]; boolean ante = true; if (re.startsWith("S:")) { ante = false; re = re.substring(2); }
    java.util.regex.Pattern subPat = q.length > 2 ? java.util.regex.Pattern.compile(q[2]) : null;
    var pat = java.util.regex.Pattern.compile(re); int n = 0;
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    for (Goal g : todo) { if (!under(g, selset())) continue;
      org.key_project.prover.sequent.SequentFormula sf = null;
      for (var x : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) { if (pat.matcher(pr(p, (de.uka.ilkd.key.logic.JTerm) x.formula())).find()) { sf = x; break; } }
      if (sf == null) { System.out.println("HAPPLY nomatch " + g.node().serialNr()); continue; }
      try { de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        var pio = new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), ante);
        var filt = new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } };
        var apps = subPat == null ? g.ruleAppIndex().getTacletAppAt(filt, pio, sv) : null;
        if (subPat != null) {
          java.util.ArrayDeque<org.key_project.logic.PosInTerm> st = new java.util.ArrayDeque<>(); st.push(org.key_project.logic.PosInTerm.getTopLevel());
          java.util.List<org.key_project.logic.PosInTerm> order = new java.util.ArrayList<>();
          java.util.ArrayDeque<org.key_project.logic.PosInTerm> qq = new java.util.ArrayDeque<>(); qq.add(org.key_project.logic.PosInTerm.getTopLevel());
          while (!qq.isEmpty()) { var pt = qq.poll(); order.add(pt); var tt = (de.uka.ilkd.key.logic.JTerm) pt.getSubTerm(sf.formula()); for (int i = 0; i < tt.arity(); i++) qq.add(pt.down(i)); }
          for (var pt : order) { var tt = (de.uka.ilkd.key.logic.JTerm) pt.getSubTerm(sf.formula()); if (!subPat.matcher(pr(p, tt)).find()) continue;
            var pio2 = new org.key_project.prover.sequent.PosInOccurrence(sf, pt, ante); var a2 = g.ruleAppIndex().getTacletAppAt(filt, pio2, sv);
            if (System.getenv("HDBG") != null) { var all = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return true; } }, pio2, sv); StringBuilder sb = new StringBuilder(); for (var x : all) sb.append(x.taclet().name()).append(' '); System.out.println("HDBG " + pt + " " + pr(p, tt).substring(0, Math.min(80, pr(p, tt).length())) + " :: " + sb); }
            if (!a2.isEmpty()) { apps = a2; break; } }
          if (apps == null) { System.out.println("HAPPLY nosub " + g.node().serialNr()); continue; }
        }
        if (apps.isEmpty()) { System.out.println("HAPPLY noapp " + g.node().serialNr()); continue; }
        de.uka.ilkd.key.rule.TacletApp ap = null;
        for (var a0 : apps) { var a1 = a0; if (!a1.complete()) a1 = a1.tryToInstantiate(sv);
          if (a1 == null) { for (var c : a0.findIfFormulaInstantiations(g.sequent(), sv)) { var c1 = c.complete() ? c : c.tryToInstantiate(sv); if (c1 != null) { a1 = c1; break; } } }
          if (a1 != null) { ap = a1; break; } }
        if (ap == null) { System.out.println("HAPPLY noinst " + g.node().serialNr() + " apps=" + apps.size() + " assumes=" + apps.head().taclet().assumesSequent()); continue; }
        g.apply(ap); n++;
      } catch (Throwable ex) { System.out.println("HAPPLY err " + g.node().serialNr() + " " + ex); }
    }
    System.out.println("HAPPLY " + tn + " " + n + " open " + p.openGoals().size());
  }
  // replace @name_ by newest skolem name_<n> occurring in the goal's sequent (max n); @@ is separator so use '%name_'
  static String skres(Proof p, Goal g, String t) {
    var m = java.util.regex.Pattern.compile("%([A-Za-z]+)_").matcher(t); StringBuffer out = new StringBuffer();
    String txt = null;
    while (m.find()) { if (txt == null) { StringBuilder sb = new StringBuilder(); for (var f : g.sequent().asList()) sb.append(pr(p, (de.uka.ilkd.key.logic.JTerm) f.formula())).append(" ;; "); txt = sb.toString(); }
      var mm = java.util.regex.Pattern.compile("\\b" + m.group(1) + "_(\\d+)\\b").matcher(txt); int best = -1; while (mm.find()) best = Math.max(best, Integer.parseInt(mm.group(1)));
      if (best < 0) return null; m.appendReplacement(out, m.group(1) + "_" + best); }
    m.appendTail(out); return out.toString();
  }
  static void collectDivs(de.uka.ilkd.key.logic.JTerm t, java.util.LinkedHashSet<de.uka.ilkd.key.logic.JTerm> out, String den) {
    if (t.op().name().toString().equals("div") && t.arity() == 2 && t.sub(1).toString().equals(den) && t.freeVars().isEmpty() && !t.containsJavaBlockRecursive()) out.add(t);
    for (int i = 0; i < t.arity(); i++) collectDivs(t.sub(i), out, den);
  }
  static void divfix(Proof p, KeYEnvironment<?> env, int steps) throws Exception {
    var services = p.getServices(); var tb = services.getTermBuilder();
    de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
    String den = tb.zTerm(4294967296L).toString();
    String vals = System.getenv("DIVVALS") == null ? "0,-1,1" : System.getenv("DIVVALS");
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    int nok = 0, nfail = 0;
    for (Goal g0 : todo) { if (!under(g0, selset())) continue;
      Goal g = g0; java.util.Set<String> tried = new java.util.HashSet<>();
      while (g != null && p.openGoals().contains(g)) {
        java.util.LinkedHashSet<de.uka.ilkd.key.logic.JTerm> ds = new java.util.LinkedHashSet<>();
        for (var sf : g.sequent()) collectDivs((de.uka.ilkd.key.logic.JTerm) sf.formula(), ds, den);
        de.uka.ilkd.key.logic.JTerm pick = null;
        for (var d : ds) if (!tried.contains(d.toString())) { pick = d; break; }
        if (pick == null) break;
        tried.add(pick.toString());
        boolean ok = false;
        for (String vs : vals.split(",")) {
          de.uka.ilkd.key.rule.NoPosTacletApp app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
          var sv = app.uninstantiatedVars().iterator().next();
          de.uka.ilkd.key.logic.JTerm f = tb.equals(pick, tb.zTerm(Long.parseLong(vs)));
          de.uka.ilkd.key.rule.TacletApp a2 = app.addCheckedInstantiation(sv, f, services, true);
          Node cutNode = g.node();
          ImmutableList<Goal> res = g.apply(a2);
          Goal show = null, use = null;
          for (Goal c : res) { boolean inSucc = false; for (var sf : c.sequent().succedent()) if (sf.formula().equals(f)) inSucc = true; if (inSucc) show = c; else use = c; }
          p.getSettings().getStrategySettings().setMaxSteps(steps);
          env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(show));
          if (isClosedBelow(cutNode, use)) { ok = true; g = use; System.out.println("DIVFIX " + g0.node().serialNr() + " " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(pick, services).replaceAll("\\s+"," ") + " = " + vs); break; }
          p.pruneProof(cutNode);
          g = null; for (Goal og : p.openGoals()) if (og.node() == cutNode) g = og;
        }
        if (ok) nok++; else { nfail++; System.out.println("DIVFAIL " + g0.node().serialNr() + " " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(pick, services).replaceAll("\\s+"," ")); }
      }
    }
    System.out.println("DIVFIX done ok=" + nok + " fail=" + nfail + " open " + p.openGoals().size());
  }
  static boolean isClosedBelow(Node cutNode, Goal use) {
    // show branch closed iff all children of cutNode except the use-goal's branch are closed
    for (int i = 0; i < cutNode.childrenCount(); i++) { Node c = cutNode.child(i); if (use != null && isAncestor(c, use.node())) continue; if (!c.isClosed()) return false; }
    return true;
  }
  static boolean isAncestor(Node a, Node n) { while (n != null) { if (n == a) return true; n = n.parent(); } return false; }

  static de.uka.ilkd.key.rule.TacletApp findApp(Goal g, String name, org.key_project.prover.sequent.SequentFormula sf, boolean antec, Proof p) {
    var sv = p.getServices().getOverlay(g.getLocalNamespaces());
    java.util.ArrayDeque<org.key_project.prover.sequent.PosInOccurrence> st = new java.util.ArrayDeque<>(); st.push(new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), antec));
    while (!st.isEmpty()) { var q = st.pop();
      var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(name); } }, q, sv);
      if (!apps.isEmpty()) { var r = apps.head().tryToInstantiate(sv); if (r != null) return r; }
      var t = q.subTerm(); for (int i = 0; i < t.arity(); i++) st.push(q.down(i)); }
    return null;
  }
  // FIXCA=funcName:taclet  for each open goal, each antecedent formula mentioning funcName: eqSymm (top), then taclet on it
  static void fixca(Proof p, KeYEnvironment<?> env, String spec) {
    String[] q = spec.split(":"); String fn = q[0]; String tn = q[1];
    List<Goal> gl = new ArrayList<>(); for (Goal g : p.openGoals()) gl.add(g);
    for (Goal g0 : gl) { Goal g = g0; int n = 0;
      for (int round = 0; round < 10; round++) {
        org.key_project.prover.sequent.SequentFormula tgt = null;
        for (var sf : g.sequent().antecedent().asList()) { String s = sf.formula().toString(); if (s.contains(fn + "(") && sf.formula().op().name().toString().equals("equals") && !s.startsWith("equals(TRUE")) { tgt = sf; break; } }
        if (tgt == null) break;
        var ap = findApp(g, "eqSymm", tgt, true, p); if (ap == null) break;
        g = g.apply(ap).head();
        org.key_project.prover.sequent.SequentFormula t2 = null; for (var sf : g.sequent().antecedent().asList()) { String s = sf.formula().toString(); if (s.startsWith("equals(TRUE") && s.contains(fn + "(")) t2 = sf; }
        if (t2 == null) break;
        boolean readd = g.ruleAppIndex().tacletIndex().lookup(tn) == null;
        if (readd) { g.ruleAppIndex().tacletIndex().add(de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name(tn)))); g.ruleAppIndex().clearIndexes(); }
        var ca = findApp(g, tn, t2, true, p);
        if (ca == null) { System.out.println("FIXCA noapp " + g0.node().serialNr()); break; }
        try { g = g.apply(ca).head(); n++; if (readd) { var ap2 = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap2 != null) { g.ruleAppIndex().tacletIndex().remove(ap2); g.ruleAppIndex().clearIndexes(); } } } catch (Throwable e) { System.out.println("FIXCA crash " + e.toString().substring(0, 80)); break; }
        break;
      }
      if (n > 0) System.out.println("FIXCA " + g0.node().serialNr() + " applied " + n);
    }
  }
}
