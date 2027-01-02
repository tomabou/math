import NR15.Survive.Stable

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}
variable {steps : ℕ → Level M} {cost : ℕ → Widths}
variable {Q E U : Finset ℕ} {s : ℕ → ℕ} {H₀ Y₀ Z₀ : Columns F} {a₀ b₀ : Col F}
  {χ : ℕ → Bool}


variable {hue : Mem Bool}
abbrev Registry := (ℕ × Mem Bool) × Mem ℕ
def addKey (z : Registry) (i : ℕ) (d : Mem ℕ) : Mem ℕ :=
  if z.1.2 i then store d (z.2 i) (i+1) else d

def fill (z : Registry) : ℕ → Mem ℕ
  | 0 => fun _ => 0
  | j+1 => addKey z (z.1.1-(j+1)) (fill z j)

def tableKeys (z : Registry) :=
  tab 0 z.1.1 (fun i => if z.1.2 i then fill z z.1.1 (z.2 i) else 0)

theorem quick_fill : Quick F (fun x : Registry => x.1.1) (fun x => fill x x.1.1) := by
  refine Quick.loop (s:=fill) (d:=fun _ => 0) (n:=fun x => x.1.1)
    (r:=fun a => addKey a.1.1 (a.1.1.1.1-(a.1.2+1)) a.2)
    (by circuit) (Quick.fixed _ ?_) (Quick.fixed _ (by circuit)) (fun x i _ => rfl) ?_
  · simp only [fill];circuit
  simp

theorem quick_keys : Quick F (fun x : Registry => x.1.1) tableKeys := by
  have b := Quick.unit (fun x : Registry => x.1.1)
  have g := (Quick.fixed (F:=F) _ Fixed.var).pair quick_fill
  let f := fun x : Registry × Mem ℕ => tab 0 x.1.1.1
    (fun i => if x.1.1.2 i then x.2 (x.1.2 i) else 0)
  refine g.after (show Quick F (fun x => x.1.1.1) f from ?_) (fun _ => le_refl _)
  exact Fixed.var.fst.fst.fst.payTab (Fixed.num 0)
    (show Fixed F (fun x : (Registry × Mem ℕ) × ℕ =>
      if x.1.1.1.2 x.2 then x.1.2 (x.1.1.2 x.2) else 0) by circuit)
      _ (Quick.unit _) (fun _ => le_add_of_nonneg_right zero_le_one)

theorem fill_mem (a : Mask V hue) (x : i ∈ V) (y : i < n)
    (l : n-k ≤ i) (rep : Mem ℕ) :
    ∃ j ∈ V, rep j = rep i ∧ j ≤ i ∧ fill ((n,hue),rep) k (rep i) = j+1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    let j := n-(k+1)
    by_cases h : hue j = true ∧ rep j = rep i
    · refine ⟨j,(a _).mp h.1,h.2,l,?_⟩
      rw [fill]
      change addKey ((n,hue),rep) j _ _ = _
      simp only [addKey,ite_eq_left h.1,h.2,store_same]
    have u : n-k ≤ i := by
      have v : j ≠ i := fun t => h ⟨t ▸ (a i).mpr x,congrArg rep t⟩
      unfold j at v;omega
    obtain ⟨w,e,t,v,z⟩ := ih u
    refine ⟨w,e,t,v,?_⟩
    rw [fill]
    change addKey ((n,hue),rep) j _ _ = _
    simp only [addKey]
    split
    next r => rw [store_other _ _ (fun l => h ⟨r,l.symm⟩),z]
    exact z

theorem registration (a : Mask V hue) (x : ∀ i ∈ V, i < n) (rep : Mem ℕ) :
    Origin V (seed (tableKeys ((n,hue),rep))) ∧
    DP.Partition V rep (seed (tableKeys ((n,hue),rep))) := by
  let r := seed (tableKeys ((n,hue),rep))
  have u (i) (hi : i ∈ V) : r i = fill ((n,hue),rep) n (rep i) - 1 ∧
      r i ∈ V ∧ rep (r i) = rep i ∧ r i ≤ i := by
    obtain ⟨j,e,f,m,g⟩ := fill_mem a hi (x i hi) (k:=n) (by omega) rep
    have y : r i = j := by
      simp only [r,seed,tableKeys,tab_in _ _ (x i hi),ite_eq_left ((a i).mpr hi),g,
        Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [y,g,Nat.add_sub_cancel]
    exact ⟨rfl,e,f,m⟩
  have t : DP.Partition V rep r := by
    intro i v j w
    exact ⟨fun d => by rw [(u i v).1,(u j w).1,d],
      fun d => by rw [← (u i v).2.2.1,← (u j w).2.2.1,d]⟩
  refine ⟨⟨⟨fun _ v => (u _ v).2.1,fun _ v =>
    (t _ (u _ v).2.1 _ v).mp (u _ v).2.2.1,fun _ v => (u _ v).2.2.2⟩,?_⟩,t⟩
  intro i h
  by_cases v : i < n
  · simp only [seed,tableKeys,tab_in _ _ v,ite_eq_right (fun y => h ((a i).mp y)),ite_true]
  simp only [seed,tableKeys,tab_out _ _ (le_of_not_gt v),ite_true]

end Wire
end NR15.WP
