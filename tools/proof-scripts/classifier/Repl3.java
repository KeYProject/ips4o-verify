import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.speclang.Contract;
import org.key_project.key.cli.prove.HeadlessProver;
import java.nio.file.*;
import java.io.*;
import java.util.*;

public class Repl3 {
  static KeYEnvironment<DefaultUserInterfaceControl> env;
  static String pr(Goal g) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices()); }
  static String succ(Goal g, int w) { String s = pr(g); int i = s.lastIndexOf("==>"); s = (i >= 0 ? s.substring(i) : s).replaceAll("\\s+", " "); return s.length() > w ? s.substring(0, w) : s; }
  static Goal find(Proof p, int id) { for (Goal g : p.openGoals()) if (g.node().serialNr() == id) return g; return null; }
  static void list(Proof p, int w) { System.out.println("OPEN " + p.openGoals().size()); for (Goal g : p.openGoals()) System.out.println("GOAL " + g.node().serialNr() + " " + succ(g, w)); System.out.println("END"); System.out.flush(); }
  public static void main(String[] a) throws Exception {
    env = KeYEnvironment.load(Paths.get(a[0]));
    Contract c = null;
    for (Contract k : env.getServices().getSpecificationRepository().getAllContracts()) if (k.getName().equals(a[1])) c = k;
    if (c == null) { System.out.println("NO CONTRACT"); System.exit(3); }
    Proof p = HeadlessProver.createProof(env, c);
    System.out.println("READY"); System.out.flush();
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    StringBuilder cur = new StringBuilder();
    String line; Goal sel = null; int width = 300;
    while ((line = in.readLine()) != null) {
      try {
      if (line.equals("QUIT")) break;
      if (line.startsWith("SAVE ")) { ProofSaver.saveToFile(Paths.get(line.substring(5).trim()), p); System.out.println("SAVED OPEN=" + p.openGoals().size()); System.out.flush(); continue; }
      if (line.startsWith("WIDTH ")) { width = Integer.parseInt(line.substring(6).trim()); continue; }
      if (line.startsWith("PROP ")) { String[] kv = line.substring(5).trim().split("\\s+"); de.uka.ilkd.key.strategy.StrategyProperties sp = p.getSettings().getStrategySettings().getActiveStrategyProperties(); sp.setProperty(kv[0], kv[1]); de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettings(p, sp); System.out.println("PROPSET " + kv[0] + "=" + p.getSettings().getStrategySettings().getActiveStrategyProperties().getProperty(kv[0])); System.out.println("END"); System.out.flush(); continue; }
      if (line.startsWith("RAWS ")) { Goal g = find(p, Integer.parseInt(line.substring(5).trim())); for (var sf : g.sequent().succedent()) System.out.println("S: " + sf.formula().toString()); System.out.println("END"); System.out.flush(); continue; }
      if (line.equals("LIST")) { list(p, width); continue; }
      if (line.startsWith("SHOW ")) { Goal g = find(p, Integer.parseInt(line.substring(5).trim())); System.out.println(g == null ? "NOGOAL" : pr(g)); System.out.println("END"); System.out.flush(); continue; }
      if (line.startsWith("SEL ")) { sel = find(p, Integer.parseInt(line.substring(4).trim())); continue; }
      if (line.startsWith("PRUNE ")) { int id = Integer.parseInt(line.substring(6).trim()); Node n = p.root(); Deque<Node> st = new ArrayDeque<>(); st.push(p.root()); Node f = null; while (!st.isEmpty()) { Node x = st.pop(); if (x.serialNr() == id) { f = x; break; } for (int i = 0; i < x.childrenCount(); i++) st.push(x.child(i)); } if (f != null) p.pruneProof(f); list(p, width); continue; }
      if (line.equals("GO")) {
        String sc = cur.toString(); cur.setLength(0);
        Path tmp = Files.createTempFile("repl", ".kps"); Files.writeString(tmp, sc);
        try {
          de.uka.ilkd.key.scripts.ProofScriptEngine eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p);
          if (sel != null) eng.setInitiallySelectedGoal(sel);
          eng.execute(env.getUi(), tmp);
          System.out.println("OK");
        } catch (Throwable e) { System.out.println("SCRIPT ERR " + String.valueOf(e.getMessage()).split("\n")[0]); Throwable t = e; while (t.getCause()!=null && t.getCause()!=t) { t=t.getCause(); System.out.println("CAUSE " + String.valueOf(t.getMessage()).split("\n")[0]); } }
        sel = null;
        list(p, width);
        continue;
      }
      cur.append(line).append("\n");
      } catch (Throwable e) { System.out.println("ERR " + e); System.out.println("END"); System.out.flush(); }
    }
    System.exit(0);
  }
}
