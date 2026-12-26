import sys
def casc(nm, vars_, feas, steps=5000):
    # nm: name of current goal; cascade on vars_[0]
    v=vars_[0]; o=""
    for k in range(0,31):
        t=f"{nm}_{k}"
        o+=f"RUN ${nm}\ncut \"{v} = {k}\";\nGO\nNAME {t} @0\nNAME {nm} @1\n"
        if len(vars_)>1 and k in feas[0]:
            o+=casc(t, vars_[1:], feas[1:], steps)
        else:
            o+=f"RUN ${t}\nauto steps={steps};\nGO\n"
    o+=f"RUN ${nm}\nauto steps={steps};\nGO\n"
    return o
def goal(serial, ndef, extra_cuts, vars_, feas, pfx):
    o=f"RUN {serial}\n"+"rule Definition_axiom_for_isLog2Of_in_de_wiesler_Constants occ=0;\n"*ndef+"macro \"nosplit-prop\";\nGO\nNAME {0} @0\n".format(pfx)
    for c in extra_cuts:
        o+=f"RUN ${pfx}\ncut \"{c}\";\nGO\nNAME {pfx} @0\nNAME {pfx}p @1\nRUN ${pfx}p\nauto steps=3000;\nGO\n"
    o+=casc(pfx, vars_, feas)
    return o
if __name__=="__main__":
    which=sys.argv[1]
    if which=="245":
        print(goal(245,1,[],["result_log2"],[[]],"E"),end="")
    if which=="698":
        print(goal(698,2,["inRangeInt(jdiv(n, 32))"],["result_log2","result_log2_0"],[range(2,9),[]],"S"),end="")
    if which=="480":
        print(goal(480,2,["inRangeInt(jdiv(n, 32))"],["result_log2","result_log2_0"],[range(7,17),[]],"T"),end="")
