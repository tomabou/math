import NR53.QuotaJoin
import NR53.StreakExtract
import NR53.DuoPass

/-! Apply the reserve argument to an actual extraction from an ordered stack of piles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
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
open Spin.Fold
variable {xs ys zs : List (Slip F (Fin n))}
variable {γ : Fin n → Bool}
open Packing

theorem compact_extract (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (q : ∀ j ∈ S, Past h π p j (part a j)) (tr : ∀ j ∈ S, Bands.Tree γ h (part a j) j)
    (l : Roll.depth z < e) :
    CompactTape γ a h S b₀ (walk e z b₀).1 := by
  induction e generalizing z a p h S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f.quiet t)]
      have size : extent S ≤ extent (a ⁻¹' S) := by
        exact card_le_card (fun j u => axes_mem.mpr (show a j ∈ S by
          rw [show a j = j from (g _ (axes_mem.mp u)).held]
          exact axes_mem.mp u))
      have o : sizeTwo ([] : List (Slip F (Fin n))) + quota γ h S ≤ 10*extent (a ⁻¹' S) := by
        rw [show sizeTwo ([] : List (Slip F (Fin n))) = 0 from rfl]
        have := quota_hi γ h S
        omega
      refine ⟨[],.nil b₀,by simp [Under],by simp [ample],?_,o⟩
      intro j g b e
      exact (t j (by rw [g,b];simp)).not_gt e |>.elim
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x other h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      have s₁ := ih (b₀:=b₀) (u.inner a₀) j₀
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (fun _ w => u.descendant a₀ (tr j v) w) (by omega)
      have s₂ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => q _ h.1) (fun _ h => tr _ h.1) (by omega)
      rw [step b]
      exact u.reattach a₀ other (tr j v) s₁ s₂

theorem compact_count (m : View A root h a B u) (t : ∀ i, TrueDepth (h i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (d : ∀ i ∉ L, (h i).2.1 = 0)
    (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k))
    (tr : ∀ k ∈ centers a L, Bands.Tree γ h (part a k) k) :
    (Branched.Reduce.Duo.pass n (extract z)).1 ≤ 10*n := by
  have f (k) (_ : k ∈ centers a L) : Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have c : Covers z a p h (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m.fixed i⟩)
  have r : CompactTape γ a h (centers a L) (start z) (extract z) :=
    compact_extract c y f tr (Nat.lt_succ_self _)
  obtain ⟨xs,x,_,_,_,l⟩ := r
  have s : (extract z).1 = xs.length := x.size.trans (zero_add _)
  have p := Branched.Reduce.Duo.pass_ok (n:=n) (t:=extract z) (xs:=xs) ⟨s,x.reads (extract z) (.refl _)⟩
  exact p.1.trans_le ((Nat.le_add_right (sizeTwo xs) _).trans (l.trans
    (Nat.mul_le_mul_left 10 (extent_le _))))

end NR53.Phys.Reader.Collect
