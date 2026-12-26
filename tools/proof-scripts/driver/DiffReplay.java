import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.*;
import de.uka.ilkd.key.proof.io.intermediate.*;
import de.uka.ilkd.key.proof.init.KeYUserProblemFile;
import de.uka.ilkd.key.rule.*;
import org.key_project.prover.sequent.*;
import org.key_project.logic.PosInTerm;
import org.key_project.util.collection.*;
import java.lang.reflect.*;
import java.nio.file.*;
import java.util.*;

/**
 * DiffReplay orig.proof(old settings, replays fully) empty.proof(new settings, no proof body) out.proof
 * Replays the intermediate tree of orig.proof onto the fresh proof of empty.proof, remapping formula
 * numbers by formula text (computed against the fully replayed old proof). Steps whose formulas are
 * missing in the new proof, or that fail to apply, are skipped if they have one child; otherwise the
 * branch is left open.
 */
public class DiffReplay {
  static IdentityHashMap<Object, String> keyCache = new IdentityHashMap<>();
  static final java.util.regex.Pattern LINE = java.util.regex.Pattern.compile("@ line \\d+");
  static final java.util.regex.Pattern LAB = java.util.regex.Pattern.compile("<<[^<>]*>>");
  static String norm(String t) { String u = LINE.matcher(t).replaceAll("@ line"); if (System.getenv("NOLAB") != null) { String v; while (!(v = LAB.matcher(u).replaceAll("")).equals(u)) u = v; } return u; }
  static String key(SequentFormula sf) {
    String s = keyCache.get(sf);
    if (s == null) { String t = norm(sf.formula().toString()); s = t.length() + ":" + Long.toHexString(h64(t)); keyCache.put(sf, s); }
    return s;
  }
  static long h64(String t) { long h = 0xcbf29ce484222325L; for (int i = 0; i < t.length(); i++) { h ^= t.charAt(i); h *= 0x100000001b3L; } return h; }

  /** map formula number fo in sequent so to number in sequent sn, or -1 */
  static int mapNr(Sequent so, Sequent sn, int fo) {
    if (fo == 0) return 0;
    boolean antec = fo <= so.antecedent().size();
    SequentFormula f = so.getFormulaByNr(fo);
    String k = key(f);
    Semisequent sso = antec ? so.antecedent() : so.succedent();
    int rank = 0;
    for (SequentFormula g : sso.asList()) { if (g == f) break; if (key(g).equals(k)) rank++; }
    Semisequent ssn = antec ? sn.antecedent() : sn.succedent();
    int idx = 0, r = 0, last = -1;
    for (SequentFormula g : ssn.asList()) { idx++; if (key(g).equals(k)) { if (r == rank) return (antec ? 0 : sn.antecedent().size()) + idx; r++; last = idx; } }
    if (last >= 0) return (antec ? 0 : sn.antecedent().size()) + last;
    return -1;
  }

  static boolean FUZZY = System.getenv("FUZZY") != null;
  static double THR = System.getenv("FUZZY") == null ? 0.8 : Double.parseDouble(System.getenv("FUZZY"));
  static int DBG = System.getenv("DBG") == null ? 0 : Integer.parseInt(System.getenv("DBG"));
  static int DBGFROM = System.getenv("DBGFROM") == null ? 0 : Integer.parseInt(System.getenv("DBGFROM"));
  static boolean SPLITAND = System.getenv("SPLITAND") != null; static int splitAdded = 0;
  static boolean needsMissing(AppIntermediate ra, Sequent so, Sequent sn) {
    if (ra instanceof TacletAppIntermediate ta) { if (mapNr(so, sn, ta.getPosInfo().first) < 0) return true; for (String x : ta.getIfSeqFormulaList()) if (mapNr(so, sn, Integer.parseInt(x)) < 0) return true; return false; }
    if (ra instanceof BuiltInAppIntermediate ba) { return mapNr(so, sn, ba.getPosInfo().first) < 0; }
    return false;
  }
  static int fuzzyUsed = 0, fuzzyApplied = 0;
  static double sim(String a, String b) {
    int n = Math.min(a.length(), b.length()); int p = 0; while (p < n && a.charAt(p) == b.charAt(p)) p++;
    int q = 0; while (q < n - p && a.charAt(a.length() - 1 - q) == b.charAt(b.length() - 1 - q)) q++;
    double s1 = (double) (p + q) / Math.max(a.length(), b.length());
    if (s1 >= THR) return s1;
    HashMap<String,Integer> ca = new HashMap<>(); String[] ta = a.split("[(),<>\\[\\] ]+"), tb2 = b.split("[(),<>\\[\\] ]+");
    for (String t : ta) ca.merge(t, 1, Integer::sum);
    int common = 0; for (String t : tb2) { Integer c = ca.get(t); if (c != null && c > 0) { common++; ca.put(t, c - 1); } }
    return Math.max(s1, 2.0 * common / (ta.length + tb2.length));
  }
  /** fuzzy: O formula missing in N; pick most similar N formula on the same side that is itself missing in O */
  static int mapFuzzy(Sequent so, Sequent sn, int fo) {
    if (fo == 0) return 0;
    boolean antec = fo <= so.antecedent().size();
    SequentFormula f = so.getFormulaByNr(fo);
    String fs = norm(f.formula().toString());
    Semisequent sso = antec ? so.antecedent() : so.succedent();
    HashSet<String> okeys = new HashSet<>(); for (SequentFormula g : sso.asList()) okeys.add(key(g));
    Semisequent ssn = antec ? sn.antecedent() : sn.succedent();
    int idx = 0, best = -1; double bs = THR;
    for (SequentFormula g : ssn.asList()) { idx++; if (okeys.contains(key(g))) continue;
      if (g.formula().op() != null && !g.formula().op().name().toString().equals(f.formula().op().name().toString())) continue;
      String gs = norm(g.formula().toString()); double x = sim(fs, gs); if (x > bs) { bs = x; best = idx; } }
    if (best < 0) { if (DBG > 0) { for (SequentFormula g : ssn.asList()) { String gs = norm(g.formula().toString()); System.out.println("DBG fuzzy cand op=" + g.formula().op().name() + " vs " + f.formula().op().name() + " sim=" + sim(fs, gs) + " inO=" + okeys.contains(key(g)) + " lens " + fs.length() + "/" + gs.length());
        int k = 0; while (k < Math.min(fs.length(), gs.length()) && fs.charAt(k) == gs.charAt(k)) k++; System.out.println("DBG at " + k + ": " + fs.substring(Math.max(0, k - 100), Math.min(fs.length(), k + 200)) + "\n||| " + gs.substring(Math.max(0, k - 100), Math.min(gs.length(), k + 200))); } } return -1; }
    return (antec ? 0 : sn.antecedent().size()) + best;
  }
  static int mapF(Sequent so, Sequent sn, int fo, boolean fz) { int x = mapNr(so, sn, fo); if (x < 0 && fz) { x = mapFuzzy(so, sn, fo); if (x >= 0) fuzzyUsed++; } return x; }

  static int skipped = 0, applied = 0, leftOpen = 0, mismatch = 0, step = 0;
  static Map<String,Integer> skipRules = new TreeMap<>();
  static Map<String,Integer> openRules = new TreeMap<>();

  public static void main(String[] a) throws Exception {
    Path orig = Paths.get(a[0]).toAbsolutePath(); Path empty = Paths.get(a[1]).toAbsolutePath();
    KeYEnvironment<DefaultUserInterfaceControl> envO = KeYEnvironment.load(orig);
    Proof pO = envO.getLoadedProof();
    System.out.println("OLD loaded open " + pO.openGoals().size() + " nodes " + pO.countNodes());
    KeYEnvironment<DefaultUserInterfaceControl> envN = KeYEnvironment.load(empty);
    Proof pN = envN.getLoadedProof();
    System.out.println("NEW created open " + pN.openGoals().size());

    IntermediatePresentationProofFileParser parser = new IntermediatePresentationProofFileParser(pO);
    KeYUserProblemFile kupf = new KeYUserProblemFile("x", orig, null, pO.getServices().getProfile());
    kupf.readProof(parser);
    BranchNodeIntermediate root = parser.getResult().parsedResult();

    Constructor<IntermediateProofReplayer> ctor = IntermediateProofReplayer.class.getDeclaredConstructor(AbstractProblemLoader.class, Proof.class);
    ctor.setAccessible(true);
    IntermediateProofReplayer rep = ctor.newInstance(null, pN);
    Method mT = IntermediateProofReplayer.class.getDeclaredMethod("constructTacletApp", TacletAppIntermediate.class, Goal.class); mT.setAccessible(true);
    Method mB = IntermediateProofReplayer.class.getDeclaredMethod("constructBuiltinApp", BuiltInAppIntermediate.class, Goal.class); mB.setAccessible(true);

    // OSS on during replay
    de.uka.ilkd.key.strategy.StrategyProperties props = pN.getSettings().getStrategySettings().getActiveStrategyProperties();
    String ossStatus = (String) props.get(de.uka.ilkd.key.strategy.StrategyProperties.OSS_OPTIONS_KEY);
    props.setProperty(de.uka.ilkd.key.strategy.StrategyProperties.OSS_OPTIONS_KEY, de.uka.ilkd.key.strategy.StrategyProperties.OSS_ON);
    de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettingsOfProof(pN, props);
    de.uka.ilkd.key.rule.OneStepSimplifier.refreshOSS(pN);

    ArrayDeque<Object[]> st = new ArrayDeque<>();
    st.push(new Object[]{pO.root(), pN.root(), root});
    long t0 = System.currentTimeMillis();
    while (!st.isEmpty()) {
      Object[] e = st.pop(); Node on = (Node) e[0]; Node nn = (Node) e[1]; NodeIntermediate ni = (NodeIntermediate) e[2];
      if (ni instanceof BranchNodeIntermediate) { if (ni.getChildren().size() == 1) st.push(new Object[]{on, nn, ni.getChildren().get(0)}); continue; }
      if (!(ni instanceof AppNodeIntermediate ai)) continue;
      Goal g = pN.getOpenGoal(nn);
      if (g == null) continue; // closed already
      if (++step % 20000 == 0) { System.out.println("STEP " + step + " applied " + applied + " skipped " + skipped + " open-left " + leftOpen + " t=" + (System.currentTimeMillis() - t0) / 1000); keyCache.clear(); }
      AppIntermediate ra = ai.getIntermediateRuleApp();
      Sequent so = on.sequent(), sn = nn.sequent();
      if (SPLITAND && needsMissing(ra, so, sn)) {
        boolean did = true; int k = 0;
        while (did && k < 20) { did = false; k++;
          HashSet<String> okeys = new HashSet<>(); for (SequentFormula x : so.antecedent().asList()) okeys.add(key(x));
          for (SequentFormula x : g.sequent().antecedent().asList()) {
            if (!x.formula().op().name().toString().equals("and")) continue;
            if (okeys.contains(key(x))) continue;
            try {
              var pio = new org.key_project.prover.sequent.PosInOccurrence(x, org.key_project.logic.PosInTerm.getTopLevel(), true);
              de.uka.ilkd.key.java.Services sv = pN.getServices().getOverlay(g.getLocalNamespaces());
              var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals("andLeft"); } }, pio, sv);
              if (apps.isEmpty()) continue;
              g = g.apply(apps.head().tryToInstantiate(sv)).head(); did = true; splitAdded++; break;
            } catch (Throwable ex) { }
          }
        }
        nn = g.node(); sn = nn.sequent();
      }
      boolean ok = false; String rn = null;
      for (int attempt = 0; attempt < (FUZZY ? 2 : 1) && !ok; attempt++) {
      boolean fz = attempt == 1;
      boolean missing = false; AppIntermediate nra = null;
      if (ra instanceof TacletAppIntermediate ta) {
        rn = ta.getRuleName();
        if (fz && (rn.startsWith("hide") || rn.equals("true_left") || rn.equals("false_right"))) break;
        int fn = mapF(so, sn, ta.getPosInfo().first, fz); if (fn < 0) missing = true;
        ImmutableList<String> ifs = ImmutableList.nil();
        for (String s : ta.getIfSeqFormulaList()) { int x = mapF(so, sn, Integer.parseInt(s), fz); if (x < 0) missing = true; ifs = ifs.append("" + x); }
        if (!missing) nra = new TacletAppIntermediate(rn, new org.key_project.util.collection.Pair<>(fn, ta.getPosInfo().second), ta.getInsts(), ifs, ta.getIfDirectFormulaList(), ta.getNewNames());
      } else if (ra instanceof BuiltInAppIntermediate ba && !(ra instanceof MergeAppIntermediate) && !(ra instanceof MergePartnerAppIntermediate)) {
        rn = ba.getRuleName();
        int fn = mapF(so, sn, ba.getPosInfo().first, fz); if (fn < 0) missing = true;
        ImmutableList<org.key_project.util.collection.Pair<Integer, PosInTerm>> ii = null;
        boolean oss = rn.equals("One Step Simplification");
        if (ba.getBuiltInIfInsts() != null) { ii = ImmutableList.nil();
          for (var p : ba.getBuiltInIfInsts()) { int x = mapF(so, sn, p.first, fz); if (x < 0) { if (!oss) missing = true; continue; } ii = ii.append(new org.key_project.util.collection.Pair<>(x, p.second)); } }
        if (!missing) nra = new BuiltInAppIntermediate(rn, new org.key_project.util.collection.Pair<>(fn, ba.getPosInfo().second), ba.getContract(), ba.getModality(), ii, ba.getNewNames());
      } else { rn = String.valueOf(ra); missing = true; }
      if (!missing) {
        try {
          pN.getServices().getNameRecorder().setProposals(ra.getNewNames());
          if (nra instanceof TacletAppIntermediate t2) g.apply((TacletApp) mT.invoke(rep, t2, g));
          else { var app = (de.uka.ilkd.key.rule.IBuiltInRuleApp) mB.invoke(rep, (BuiltInAppIntermediate) nra, g); if (!app.complete()) app = app.tryToInstantiate(g); g.apply(app); }
          ok = true; if (fz) fuzzyApplied++;
        } catch (Throwable ex) { ok = false; if (DBG > 0) { DBG--; System.out.println("DBG fail " + rn + " fz=" + fz + " " + ex + " cause " + (ex.getCause() == null ? "" : ex.getCause().toString())); } }
      } else if (DBG > 0 && fz == FUZZY && step > DBGFROM) { DBG--; int pf0 = (ra instanceof TacletAppIntermediate t3 ? t3.getPosInfo().first : (ra instanceof BuiltInAppIntermediate b3 ? b3.getPosInfo().first : -9)); System.out.println("DBG missing step " + step + " " + rn + " fz=" + fz + " posFormula=" + pf0 + " :: " + (pf0 > 0 ? norm(so.getFormulaByNr(pf0).formula().toString()).substring(0, Math.min(400, norm(so.getFormulaByNr(pf0).formula().toString()).length())) : ""));
      }
      }
      LinkedList<NodeIntermediate> ich = ai.getChildren();
      int oc = on.childrenCount();
      if (ok) {
        applied++;
        int nc = nn.childrenCount();
        if (nc != oc) { mismatch++; System.out.println("MISMATCH children " + rn + " old " + oc + " new " + nc + " at new node " + nn.serialNr()); continue; }
        for (int i = oc - 1; i >= 0; i--) { if (i < ich.size()) st.push(new Object[]{on.child(i), nn.child(i), ich.get(i)}); }
      } else {
        if (oc == 1 && ich.size() == 1) { skipped++; skipRules.merge(rn, 1, Integer::sum); st.push(new Object[]{on.child(0), nn, ich.get(0)}); }
        else { leftOpen++; openRules.merge(rn + "/" + oc, 1, Integer::sum); }
      }
    }
    props.setProperty(de.uka.ilkd.key.strategy.StrategyProperties.OSS_OPTIONS_KEY, ossStatus);
    de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettingsOfProof(pN, props);
    de.uka.ilkd.key.rule.OneStepSimplifier.refreshOSS(pN);
    System.out.println("DONE steps " + step + " applied " + applied + " skipped " + skipped + " leftOpen " + leftOpen + " mismatch " + mismatch + " fuzzyApplied " + fuzzyApplied + " splitAdded " + splitAdded + " open " + pN.openGoals().size());
    System.out.println("SKIPRULES " + skipRules);
    System.out.println("OPENRULES " + openRules);
    ProofSaver.saveToFile(Paths.get(a[2]), pN);
    System.out.println("SAVED");
    System.exit(0);
  }
}
