import WLMI.ThreadBits.EpochRun

/-! # Search repetition, timeouts, and terminal flush -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

abbrev launch (he : Ready C α E b j) :=
  domainOf (Twin.Proofs.WLMI.Epoch.phase C.link he.rack E E he.twin 0)

theorem together {U X Y Z A : Type} {I : Link U U} {H : Link X X} {J : Link Y Y}
    {G : Link Z Z} {f : U × X → Y} {p : Build K f r}
    {q : Cmd K Y Z} {s : Cmd K (U × Z) A}
    (L : Laws C) (hp : Twin.Program C.link (Twin.pair I H) J p.program p.program)
    (hq : Twin.Program C.link J G q q) (x : U × X) (ha : plain (tree p.program))
    (hb : C.safe j (tree q) (J.repr (f x)))
    (P : Z → Prop) (hz : P (q.run (f x)).1)
    (hc : ∀ z, P z → C.safe j (tree s) ((Twin.pair I G).repr (x.1,z))) :
    C.safe j (tree (Cmd.seq (.pair (.atom .fst) (.seq p.program q)) s))
      ((Twin.pair I H).repr x) :=
  Runs.use _ ((Runs.plain (A:=.atom .fst) rfl (C.out_fst _)).pair
    ((Runs.plain ha (C.repr (p:=p) hp x)).seq (Runs.mk hb (L.run hq _)))) (hc _ hz)

theorem closeAux {H : Press K l n d k τ} (hp : Panels.Ready C α H b j)
    (x : Walk K n d k) (hv : Joint C.g (Values x.2.B) b)
    (v : Flag.Alphabet K l) (he : v = α.val) :
    C.safe j (tree (Epoch.closeCode H).program)
      ((domainOf (Twin.Proofs.WLMI.Epoch.closeCode C.link H H hp.mirror)).repr (v,x)) :=
  he.symm ▸ close hp x hv

theorem Ready.phase (he : Ready C α E (cost C.g n d k a d) j)
    (L : Laws C) (T : ℕ) (hb : Joint C.g (BaseCells w) a) (x : Launch K n d l)
    (hx : x.1 = α.val) (hs : Saved w k x.2.2.1.2.1 x.2.2.1.2.2) :
    C.safe j (tree (Epoch.phase E T)) ((launch he).repr x) := by
  let y := Epoch.start J E.hn k x
  have hy : Safe w y.2.1.2 := begin_safe E.hk hs
  have hf : Exact E.press x.1 := by rw [hx]; exact exact_good _ α
  have hv : Safe w ((Epoch.run E T).run y).1.2 := epoch_safe E T y hy hf
  exact EpochChecks.together (p:=Epoch.startCode J E.hn E.hh (d:=d) (k:=k) (l:=l))
    (q:=Epoch.run E T) (s:=(Epoch.closeCode E.press).program) L
    (Twin.Proofs.WLMI.Epoch.startCode C.link J J he.rack E.hn E.hh)
    (Twin.Proofs.WLMI.Epoch.run C.link he.rack E E he.twin T) x
    (start he.forest E.hn E.hh d k l) (he.run L T hb y hx hy)
    (fun z : Walk K n d k => Safe w z.2) hv
    (fun z hz => closeAux he.press z (hz.height hb) x.1 hx)

end WLMI.ThreadBits.EpochChecks
end
