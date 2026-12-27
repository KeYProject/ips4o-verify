import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.speclang.Contract;
import org.key_project.key.cli.prove.HeadlessProver;
import org.key_project.key.cli.script.ScriptInterpreter;
import java.nio.file.*;
import java.io.*;
import java.util.*;

public class Drv {
  public static void main(String[] a) throws Exception {
    Path load = Paths.get(a[0]); String cname = a[1]; Path script = Paths.get(a[2]); Path out = Paths.get(a[3]);
    KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(load);
    Contract c = null;
    for (Contract k : env.getServices().getSpecificationRepository().getAllContracts())
      if (k.getName().equals(cname)) c = k;
    if (c == null) { System.out.println("NO CONTRACT " + cname); System.exit(3); }
    Proof p = HeadlessProver.createProof(env, c);
    if (a[2].endsWith(".kps")) {
      de.uka.ilkd.key.scripts.ProofScriptEngine eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p);
      try { eng.execute(env.getUi(), script); } catch (Exception e) { System.out.println("SCRIPT ERR " + e); }
      int open = p.openGoals().size();
      System.out.println("OPEN " + open); for (de.uka.ilkd.key.proof.Goal g : p.openGoals()) { System.out.println("GOAL " + g.node().serialNr() + "\n" + de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices())); if (System.getenv("ALLG")==null) break; }
      if (open == 0 || a.length > 4) ProofSaver.saveToFile(out, p);
      System.exit(open == 0 ? 0 : 1);
    }
    PrintWriter pw = new PrintWriter(System.out, true);
    ScriptInterpreter si = new ScriptInterpreter(c, p, env.getUi(), 600000L, pw);
    for (String l : Files.readAllLines(script)) {
      if (l.trim().isEmpty()) continue;
      boolean ok = si.executeLine(l);
      if (!ok) { System.out.println("STOP at: " + l); break; }
    }
    int open = p.openGoals().size();
    System.out.println("OPEN " + open); for (de.uka.ilkd.key.proof.Goal g : p.openGoals()) { System.out.println("GOAL " + g.node().serialNr() + "\n" + de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices())); if (System.getenv("ALLG")==null) break; }
    if (open == 0 || a.length > 4) ProofSaver.saveToFile(out, p);
    System.exit(open == 0 ? 0 : 1);
  }
}
