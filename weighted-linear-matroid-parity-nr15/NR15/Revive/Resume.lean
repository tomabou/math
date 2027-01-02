import NR15.Revive.Saldo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}

theorem Shrinks.columns (z : Shrinks b D c D') :
    cols b ∩ rows c = cols c := by
  ext i
  refine mem_inter.trans ⟨fun g => col.mpr ⟨g.2,z.cut.le.trans (col.mp g.1).2⟩,?_⟩
  exact fun a => ⟨col.mpr ⟨z.sub (Gate.sub c a),z.cut.ge.trans (col.mp a).2⟩,Gate.sub c a⟩

theorem Ruled.shrink (q : Ruled p T P 0 r₀) (h : Shrinks b D c D') :
    let r := restore u c r₀.2
    Saved c D' r ∧ Potential b a.1 t c r P T := by
  obtain ⟨g,v,o,rt,H,w,e⟩ := q
  have f : P = ∅ := by
    rcases g.correct with a|⟨i,_,x,_⟩
    · exact a.2.1
    omega
  subst P
  rw [e]
  change Done p v o rt H T none at w
  refine w.saved h.columns (fun i l j y => (h.copies i l j y).mp) ?_
  refine w.noHit (fun _ => by rw [h.columns];exact tr_iff) h.sub
    (by rw [h.columns];exact h.live.dag) ?_
  intro i g
  have g' := h.columns ▸ g
  exact ⟨(h.input _ g').trans (p.ink_at (sub b (mem_inter.mp g).1)).symm,h.values _ g'⟩

theorem Ruled.moved (q : Ruled p T P (i+1) r₀)
    (h : Moves b D c D' (leftOf b D t i) (rightOf b D t i) P E B Y)
    (z : Settled c D' mask) :
    let r := restore u (keep c mask) r₀.2
    Saved (keep c mask) D' r ∧ Potential b a.1 t (keep c mask) r P T := by
  obtain ⟨g,v,o,rt,H,w,e⟩ := q
  have f : Best (rows b) (task b D t i) P := by
    rcases g.correct with a|⟨j,_,m,_,y⟩
    · exact False.elim ((Nat.succ_ne_zero _) a.1)
    exact Nat.succ.inj m ▸ y
  rw [e]
  change Done p v o rt H T (some (attempt b t i)) at w
  have eq := h.columns z
  refine w.saved eq (fun i l j y => (h.copies i (z.tr l) j (z.tr y)).mp) ?_
  apply w.transfer (Y₀:=Y) (fun _ => by rw [eq];exact tr_iff) _ (h.change p)
  · simp only [attempt,at_slot];exact h.bestB.ok
  · simp only [attempt,at_slot]
    exact fun j y => mem_living.mpr (h.reach (z.row_iff.mp y))
  · rw [eq];exact (h.ok z).dag
  · intro j v n
    exact (h.input _ (z.tr (eq ▸ v)) n).trans (p.ink_at (sub b (mem_inter.mp v).1)).symm
  · simp only [attempt,at_slot]
    exact fun _ v => h.project _ (z.row_iff.mp v)
  · intro j v k a
    have t₀ : j ∈ cols (keep c mask) := eq ▸ v
    exact (z.eq t₀ a).trans (h.act_eq (z.row_iff.mp a) (z.tr t₀))
  · simp only [attempt,at_slot];exact f

theorem quick_restore :
    Quick F (fun x : Spec × Board × Mem ℕ => tall x.1 + extent x.2.1)
      (fun x => restore x.1 x.2.1 x.2.2) := by
  have h := Quick.fixed (F:=F) (fun x : Spec × Board × Mem ℕ => tall x.1 + extent x.2.1) Fixed.var
  have v := h.second.first.after quick_transit fun _ => Nat.le_add_left _ _
  exact (((h.first.thenFixed (g:=tall) (by circuit)).pair v).pair h.second.second).after
    quick_keys fun _ => Nat.le_add_right _ _


end NR15.Gate
