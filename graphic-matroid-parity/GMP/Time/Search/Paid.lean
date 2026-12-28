import GMP.Time.Search.Write

/-!
# Amortization for a complete scalar search operation

A mutation pays for both the old and the new registrations, and
retains an allowance proportional to the size of its output roll.
All credit is a function of the same state as the execution.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {I : Type} {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}
  {f : I × Sources → Run Packet} {arg : I}

structure Written (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (k : ℕ) (x y : Node n m) (w : State (Node n m) Bit)
    (fn : Node n m → Physical.Code (Node n m)) (q : Core) (z : Run (Order × Core)) : Prop where
  rows : z.1.2.data.rows = q.data.rows
  patch : z.1.2.data.codes = (Change.revise (z.1.1.1,q.data.rows,q.data.codes)).1.2
  state : ∃ g, z.1.2.Ready G s w g ∧
    Physical.Advances (config G.matrix s) (baseAt G s) t w fn g
  bill : ∃ xs live, Action G.matrix s t k x y w z.1.1.1 xs live ∧
    z.1.1.2 = Roll.encode ((config G.matrix s).height w) live xs ∧
    z.2 + 192*xs.length + z.1.2.credit G s ≤ q.credit G s

private theorem balance {x y a b z u v r N : ℕ} (hb : b ≤ a+10)
    (hz : z ≤ 116+108*r) (ha : a+y ≤ 282+203*r+x)
    (growth : v = u + r) (live : 0 < r) (limit : v < N) :
    z+b+1+192*r + (y+912*(N-v)) ≤ x+912*(N-u) := by omega

private theorem post_bill {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
    {r : Roll.Data} {z : ℕ} (ok : q.Ready G s t fn)
    (act : Action G.matrix s t k x y w d xs live)
    (one : z ≤ 116 + 108*xs.length)
    (pa : Run (Order × Registry))
    (same : pa.1.2.rows = q.data.rows)
    (patch : pa.1.2.codes = (Change.revise (d,q.data.rows,q.data.codes)).1.2)
    (advance : ∃ g, pa.1.2.Ready G s w g ∧ Physical.Advances (config G.matrix s) (baseAt G s) t w fn g)
    (history : ∀ g, pa.1.2.Ready G s w g → Lineage G.matrix s w g)
    (two : pa.2 + pa.1.2.group.charge ≤ 282 + 203*xs.length + q.data.group.charge)
    (roll : r = Roll.encode ((config G.matrix s).height w) live xs)
    (b : Run (Order × Core)) (val : b.1 = ((d,r),q.post d pa.1.2)) (tm : b.2 ≤ pa.2 + 10) :
    Written G s t k x y w fn q (b.1,z+b.2+1) := by
  obtain ⟨g,new,adv⟩ := advance
  have next := ok.post act new (history _ new)
  rw [val]
  refine ⟨same,patch,⟨g,next,adv⟩,xs,live,act,roll,?_⟩
  simp only [credit,next.journal,ok.journal]
  exact balance tm one two (act.label_growth ok.directory.ok) act.positive (Cuts.label_room n m w)

private theorem published_codes {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
    {r : Roll.Data} (ok : q.Ready G s t fn) (post : valid G.matrix s w)
    (act : Action G.matrix s t k x y w d xs live)
    (roll : r = Roll.encode ((config G.matrix s).height w) live xs) :
    (Registry.publish ((d,r),q.data)).1.2.codes =
      (Change.revise (d,q.data.rows,q.data.codes)).1.2 := by
  have g := (ok.directory.group.publish ok.directory.ok post act roll).1
  have a := (ok.directory.flags.publish ok.directory.ok act roll).1
  simp only [Registry.publish,Cost.bind,Cost.frame,ret,g,a]

private theorem after_publish {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
    {r : Roll.Data} {z : ℕ} (ok : q.Ready G s t fn)
    (hs : UMP.Independent G.matrix s) (after : valid G.matrix s w)
    (act : Action G.matrix s t k x y w d xs live)
    (one : z ≤ 116 + 108*xs.length) (roll : r = Roll.encode ((config G.matrix s).height w) live xs) :
    let b := publish ((d,r),q)
    Written G s t k x y w fn q (b.1,z+b.2+1) := by
  obtain ⟨keep,same,advance,two⟩ := ok.directory.publish hs after act roll
  obtain ⟨val,tm⟩ := publish_eq (d,r) q keep
  exact post_bill ok act one _ same (published_codes ok after act roll) advance
    (ok.directory.lineage ok.lineage hs after act roll) two roll _ val tm

private theorem swapped {a : Workspace} {b : Run (Order × Core)}
    (z : Written G s t k x y w fn (q.swapWork a) b) :
    Written G s t k x y w fn q b := ⟨z.rows,z.patch,z.state,z.bill⟩

private theorem after_issue {z : Run Packet} (ok : q.Ready G s t fn)
    (hs : UMP.Independent G.matrix s) (after : valid G.matrix s w)
    (send : Issued G.matrix s t k x y w q.guide q.stamps z) :
    let b := publish (z.1.1,q.swapWork z.1.2.2.1)
    Written G s t k x y w fn q (b.1,z.2+b.2+1) := by
  rcases z with ⟨⟨⟨d,r⟩,u,v,p⟩,i⟩
  obtain ⟨xs,live,act,roll,one⟩ := send.action
  exact swapped (after_publish (ok.swap send.reuse) hs after act one roll)

theorem Ready.write (ok : q.Ready G s t fn) (hs : UMP.Independent G.matrix s)
    (after : valid G.matrix s w)
    (send : Issued G.matrix s t k x y w q.guide q.stamps (f (arg,q.sources))) :
    Written G s t k x y w fn q (Core.write f (arg,q)) := by
  rw [write_eq send]
  exact after_issue ok hs after send

end GMP.Search.Change.Core
