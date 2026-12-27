import WLMI.ThreadBits.PanelRoll
/-! # Guarded insertion into the current journal -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss WLMI.Model
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a : ℕ} {x : V} {B : Pack K n d k} {H : Press K l n d k τ}
    {α : Weave.Good K l} {w : Base K n d} {z : Journal K n d k}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

abbrev checkIn (C : Machine K) (n d l : ℕ) (hk : 0 < k) :=
  domainOf (Twin.Proofs.WLMI.Panel.permittedCode C.link (n:=n) (d:=d) (l:=l) hk)

theorem gate (hk : 0 < k) (u : PopIn K n d k l)
    (h : Joint C.g (Values u.2.2.2.2.B) b) :
    C.safe b (tree (permittedCode (K:=K) (n:=n) (d:=d) (l:=l) hk).program)
      ((checkIn C n d l hk).repr u) := by
  apply C.branch (C.free rfl) _ (C.free rfl)
  apply C.branch _ (C.free rfl) (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.seq (C.free rfl)
  threadOut C
  simp only [C.out_atom (o:=.index _ _) rfl, C.out_atom (o:=.nzero) rfl]
  exact (value h ⟨0,hk⟩ u.2.1.1 u.2.1.2.2 0).check

theorem Ready.core (hp : Ready C α H (cost C.g n d k a d) j) (hk : 0 < k) (T : ℕ)
    (hfee : fee C.g k (cost C.g n d k a d) ≤ j)
    (hb : Joint C.g (BaseCells w) a) (u : PopIn K n d k l) (hu : u.1.1 = α.val)
    (hz : Safe w u.2.2.2.2) (hf : permitted u.2.2.2.2 u.2.1.1 u.2.1.2.2 = true) :
    C.safe j (tree (corePop H hk T).program) ((checkIn C n d l hk).repr u) := by
  apply C.pair
  · apply C.free
    repeat first | exact SpineChecks.info n T | exact Pending.change_plain | apply cat |
      apply fork | apply SparseChecks.plain_opt | apply Trees.plain_branch | rfl
  apply C.seq (C.free rfl)
  simp only [id,Build.meter,Build.limit]
  threadOut C
  obtain ⟨⟨_,_⟩,g,s,v⟩ := u
  dsimp only at hu
  subst_vars
  change C.safe _ _ (.prod _ (.prod _ (.prod _ (.prod _ (Value.read g.2.2.val (.array fun i => .nat (v.1.c i)))))))
  rw [Value.read,dite_eq_left g.2.2.isLt]
  exact hp.put hk hfee hb hz hf (v.1.c g.2.2)


theorem Ready.checked (hp : Ready C α H (cost C.g n d k a d) j) (L : Laws C) (hk : 0 < k)
    (T : ℕ) (hfee : fee C.g k (cost C.g n d k a d) ≤ j)
    (hb : Joint C.g (BaseCells w) a) (u : PopIn K n d k l) (hu : u.1.1 = α.val)
    (hz : Safe w u.2.2.2.2) :
    C.safe j (tree (checkedCode H hk T).program) ((checkIn C n d l hk).repr u) := by
  apply L.branch (C.mono (gate hk u (hz.height hb)) ((Nat.le_add_right ..).trans hfee))
    _ (fun _ => C.free rfl)
  intro hy
  erw [C.repr (p:=Panel.permittedCode hk)
    (Twin.Proofs.WLMI.Panel.permittedCode C.link hk) u] at hy
  exact hp.core hk T hfee hb u hu hz hy

abbrev input (hp : Ready C α H b j) (hk : 0 < k) (T : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Panel.undo C.link H H hp.mirror hk T)

theorem Ready.undo (hp : Ready C α H (cost C.g n d k a d) j) (L : Laws C) (hk : 0 < k)
    (T : ℕ) (hfee : fee C.g k (cost C.g n d k a d) ≤ j)
    (hb : Joint C.g (BaseCells w) a) (u : RunIn K n d k l) (hu : u.1 = α.val)
    (hz : Safe w u.2.2.2) :
    C.safe j (tree (Panel.undo H hk T)) ((input hp hk T).repr u) := by
  apply L.pop (Twin.Proofs.WLMI.Panel.checkedCode C.link H H hp.mirror hk T) u u.2.1 u.2.2
    _ _ (fun _ z => Safe w z.2) hz
  · intro g s v hv
    exact ⟨hp.checked L hk T hfee hb (u,g,s,v) hu hv,
      hv.pop hk u (by rw [hu]; exact exact_good H α) g s⟩
  · exact Runs.plain rfl (by threadOut C; rfl)
  · exact Runs.plain rfl (by threadOut C; rfl)

end WLMI.ThreadBits.Panels
end
