import NR15.Flag.PaletteLink

/-! An aligned permutation on the full roster, computed without
performing any matrix operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Palette
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {X : Type}
  {x y : Ids} {S V : Finset ℕ} {a b : Mem Bool} {p q : ℕ}


theorem aligned {f : ℕ → ℕ} (h : Stack.Lists x S) (v : Stack.Lists y V)
    (e : Coupled S V a b f) : Coupled S V a b (join x y a b) := by
  have k (u : Bool) :=
    linked (listed (a:=a) h u) (listed (a:=b) v u) (e.carded u)
  have t (p : ℕ) (m : p ∈ S) : join x y a b p ∈ V ∧ b (join x y a b p) = a p := by
    have r := (k (a p)).mapsTo (inside.mpr m)
    exact ⟨(mem_filter.mp r).1,of_decide_eq_true (mem_filter.mp r).2⟩
  refine ⟨⟨fun i m => (t i m).1,?_,?_⟩,fun i m => (t i m).2⟩
  · intro i m j q l
    have u : a j = a i := (t j q).2.symm.trans ((congrArg b l.symm).trans (t i m).2)
    have g := (inside (a:=a)).mpr q
    unfold join at l
    rw [u] at g l
    exact (k _).injOn (inside.mpr m) g l
  intro i m
  obtain ⟨j,l,r⟩ := (k (b i)).surjOn (inside.mpr m)
  have u : a j = b i := of_decide_eq_true (mem_filter.mp l).2
  exact ⟨j,(mem_filter.mp l).1,by unfold join;rw [u];exact r⟩

abbrev Input := (Ids × Ids) × Mem Bool × Mem Bool
def byColor (x : Input) (u : Bool) :=
  link (take x.1.1 x.2.1 u) (take x.1.2 x.2.2 u)
def merge (x : Input) :=
  scatter x.1.1.1 x.1.1.2 (fun i => join x.1.1 x.1.2 x.2.1 x.2.2 (x.1.1.2 i)) (fun _ => 0)

theorem agrees (h : Stack.Lists x S) (m : p ∈ S) :
    merge ((x,y),a,b) p = join x y a b p := by
  obtain ⟨i,g,rfl⟩ := h.exists m
  exact scatter_on g (fun j _ e => congrArg (join x y a b) e.symm)

end NR15.Flag.Ordered.Palette

