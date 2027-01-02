import NR53.TieLabWindow
import NR53.RepairSpent

/-! Measure each affected axis by the sum of its actual recorded lengths. The two recursive collector inputs divide this sum. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.ByOwner
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
variable {w : ℕ}

def partialSpan (b : Replace.Packet F) (w k : ℕ) :=
  ∑ o ∈ Finset.range k, if (b.2.1.2 o).2.2.2.2 w then (b.2.1.2 o).2.2.2.1.toNat else 0

def spanAt (b : Replace.Packet F) (w : ℕ) := partialSpan b w b.1

theorem span_push (z : Layer F) (b : Replace.Packet F) (w : ℕ) :
    spanAt (push z b) w =
      spanAt b w + if area z (pivot z) w then (z.2.2 (pivot z)).1 else 0 := by
  unfold spanAt partialSpan push addLine
  rw [sum_range_succ]
  congr 1
  · refine sum_congr rfl (fun j h => ?_)
    simp only [store,ite_eq_right (mem_range.mp h).ne]
  · simp [line]

theorem divide_span (m : AtHead z a p h S j d t) (k : Fin n) :
    Repair.length ((kids z).2.2 k.val) +
      (if area z (pivot z) k.val then (z.2.2 (pivot z)).1 else 0) +
      Repair.length ((tail z).2.2 k.val) = Repair.length (z.2.2 k.val) := by
  have l : k.val < z.1.1.1 := k.isLt.trans_eq m.size.symm
  have v : Repair.length (blankPile F) = 0 := by simp [Repair.length,blankPile]
  cases u : area z (pivot z) k.val
  · simp [kids,tail,isolate,tab_in _ _ l,u,v]
  have m₀ := (m.mask k).mp u
  have b : 0 < (z.2.2 k.val).2.1 := by
    rw [(m.old _ (m.here m₀)).height]
    exact m.points.exists_at _ m₀
  have y := (m.old _ (m.here m₀)).len.trans (m.len _ m₀)
  simp only [kids,tail,isolate,tab_in _ _ l,u,ite_true,ite_false,Bool.false_eq_true,v]
  rw [Repair.length_pop b,y,m.chosen,m.length]
  omega

/-! The stack extraction never invents additional length on a physical path. -/
set_option maxHeartbeats 900000 in
theorem span_walk (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e) (k : Fin n) :
    spanAt (walk e z b₀).1 k.val ≤ spanAt b₀ k.val + Repair.length (z.2.2 k.val) := by
  induction e generalizing z a p h S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f.quiet t)]
      exact Nat.le_add_right _ _
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      have f₁ := ih (b₀:=b₀) (u.inner a₀) j₀
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (by omega)
      have f₂ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => q _ h.1) (by omega)
      rw [step b]
      rw [span_push] at f₂
      have w := divide_span u k
      dsimp only
      omega

theorem span_full (m : View A root h a B u) (t : ∀ i, TrueDepth (h i))
    (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a Set.univ, Shelf s p h k (part a k) (T k))
    (k : Fin n) :
    spanAt (extract z) k.val ≤ Repair.length (z.2.2 k.val) := by
  have f (k) (_ : k ∈ centers a Set.univ) :
      Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have c : Covers z a p h (centers a Set.univ) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    exact fun i b => (b ⟨Set.mem_univ _,m.fixed i⟩).elim
  have w := span_walk (b₀:=start z) c y f (Nat.lt_succ_self _) k
  rw [show spanAt (start z) k.val = 0 by simp [spanAt,partialSpan,start],zero_add] at w
  exact w

end NR53.Phys.Reader.Collect.ByOwner
