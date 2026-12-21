import WLMI.Blocking.MenuAccount

/-! # The complete adaptive blocking routine -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Menu
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l b j M χ t r f f' g u a s H₀ : ℕ}
  {D : Tab K n (n+n)} {p q : Wt (n+n)}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {A : Base K n d} {J : Bands.Rack K n h}

variable {T : ℕ}
structure Entry (W : Supply n d k h l χ) (f : ℕ) where
  M : ℕ
  j : ℕ
  b : ℕ
  good : Choice n k f M j b
  engine : ∀ o : Twin.World, Engine (@Bands.rack o.El _ n h _ W.hn W.hn W.near)
    d k l b j M χ (pressFee n d k χ)
  joint : coherent% engine

variable (W : Supply n d k h l χ)
def tableOf (i : Fin (n+1)) : Entry W (min i.val (k^2)) :=
  let c := W.chosen (min_le_right i.val (k^2))
  ⟨_,_,_,c,fun o => assemble W c (W.press o) (W.tiles c o),assembly_ok W c⟩

def casesAt (T : ℕ) (i : Fin (n+1)) : Call K n d l :=
  phase ((tableOf W i).engine (Twin.world K)) T

theorem cases_coherent (T : ℕ) (i : Fin (n+1)) :
    coherent% (fun o : Twin.World => casesAt (K:=o.El) W T i) := by
  intro a b R
  exact Twin.Proofs.WLMI.Epoch.phase R _ _ _ ((tableOf W i).joint a b R) T

set_option linter.dupNamespace false in
theorem _root_.WLMI.Twin.Proofs.WLMI.Menu.casesAt {K parallel_K : Type}
    (evidence_K : Twin.Link K parallel_K)
    [Field K] [parallel_f : Field parallel_K] [DecidableEq K] [parallel_d : DecidableEq parallel_K]
    {n d k h l χ : ℕ} (W : Supply n d k h l χ) (T : ℕ) (i : Fin (n+1)) :
    type_of% (cases_coherent W T i (Twin.world K) (Twin.world parallel_K) evidence_K) :=
  cases_coherent W T i (Twin.world K) (Twin.world parallel_K) evidence_K

def program (T : ℕ) : Call K n d l :=
  selectCode W.toSizes (casesAt W T)

mirror_code WLMI.Menu.program

theorem apply_case (α : Weave.Good K l) (hs : Start D (partition K n) p q T F)
    (i : Fin (n+1)) (he : i.val = defect F.1)
    (w : Bits (n+n) l) (A : Base K n d) (s : ℕ) :
    let x : Launch K n d l := (α.val,q,station p F A s,w)
    ((program W T).run x).1 = ((casesAt W T i).run x).1 ∧
      ((program W T).run x).2 ≤ fees n h + ((casesAt W T i).run x).2 := by
  let x : Launch K n d l := (α.val,q,station p F A s,w)
  have hx : index x = i := Fin.ext ((index_val hs.valid A α.val w).trans he.symm)
  have ht := select W.toSizes (casesAt W T) x
  rw [hx] at ht; exact ht

def danger (n h : ℕ) := 1000*(h+4)^2*n^4
def cap (n k h l χ : ℕ) := 18*weight h l χ*n*k^3

theorem program_ok (α : Weave.Good K l) (hs : Start D (partition K n) p q T F)
    (hb : F.1.2.1 = partition K n) (ha : Stored A F.1) (hx : Space A s)
    (hd : s+2*Layer.count T p q F+(k+k) ≤ d) (hf : defect F.1 ≤ k^2) :
    let V := Layer.block T p q F
    let a := Layer.count T p q F
    ∃ A' s' R, Stored A' V.1 ∧ Space A' s' ∧ V.1.2.1 = partition K n ∧
      s' ≤ s+2*a+(k+k) ∧ defect F.1 * R ≤ cap n k h l χ ∧
      Likely (fun w => let v := (program W T).run (α.val,q,station p F A s,w)
        v.1 = station p V A' s' ∧ 100000*(n+1) + v.2 ≤
          total n k h l χ (defect F.1) a + (defect F.1 - defect V.1)*R) (danger n h) := by
  let i : Fin (n+1) := ⟨defect F.1,by unfold defect; omega⟩
  let o := tableOf W i
  have hc : Choice n k (defect F.1) o.M o.j o.b := by
    have ht := o.good
    exact (congrArg (fun f => Choice n k f o.M o.j o.b) (min_eq_left (show i.val ≤ k^2 from hf))).mp ht
  obtain ⟨A',s',f,g₁,g₂,g₃,g₄,g₅,_,g⟩ := phase_ok (o.engine (Twin.world K)) α hs hb ha hx hd
  refine ⟨A',s',perSearch n d k h l o.b o.j o.M χ,g₁,g₂,g₃,g₄,
    search W.toSizes hc, (g.loosen (danger_le W.toSizes hc)).map ?_⟩
  intro w hw
  obtain ⟨he,ht⟩ := apply_case W (q:=q) α hs i rfl w A s
  refine ⟨he.trans hw.1,?_⟩
  apply le_trans _ (booked W.toSizes hc g₅)
  rw [add_assoc (100000*(n+1))]
  exact Nat.add_le_add_left (ht.trans (Nat.add_le_add_left hw.2 _)) _

end WLMI.Menu
