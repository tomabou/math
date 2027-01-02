import NR53.RibbonRead

/-! An interval of the actual collector appends just its own records to the destination packet. Trace witnesses survive arbitrary later appends. -/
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
open Bands Spin.Fold
variable {γ : Fin n → Bool} {xs ys : List (Slip F (Fin n))}

structure Written (n : ℕ) (b₀ b₁ : Replace.Packet F) (xs : List (Slip F (Fin n))) : Prop where
  kept : Prefix b₀ b₁
  length : b₀.1 + xs.length = b₁.1
  has : ∀ b₂, Prefix b₁ b₂ → Read (Branched.orderTag n b₂) b₀.1 xs

theorem Written.empty (n : ℕ) (b₀ : Replace.Packet F) : Written n b₀ b₀ [] :=
  ⟨.refl _,rfl,fun _ _ => trivial⟩

theorem Written.join (g : Written n b₀ b₁ xs) (u : Written n b₁ b₂ ys) :
    Written n b₀ b₂ (ys ++ xs) := by
  refine ⟨g.kept.trans u.kept,?_,?_⟩
  · rw [List.length_append,Nat.add_comm ys.length,← Nat.add_assoc,g.length,u.length]
  intro w e
  rw [read_append,g.length]
  exact ⟨u.has _ e,g.has _ (u.kept.trans e)⟩

def letter (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) (t : ℕ) : Slip F (Fin n) :=
  ⟨part a j,j,d.price j,t,vector j d (part a j)⟩

theorem Written.raise (g : Written n b₀ b₁ xs) (u : AtHead z a p h S j d t) :
    Written n b₀ (push z b₁) (letter a j d t :: xs) := by
  refine ⟨g.kept.trans (.append _ _),?_,?_⟩
  · rw [List.length_cons,← Nat.add_assoc,g.length];rfl
  intro w e
  rw [Read,g.length]
  exact ⟨has_iff.mpr (u.entry (π:=p) (s:=p) (A₀:=LinearEquiv.refl _ _) e),
    g.has _ ((Prefix.append _ _).trans e)⟩

/-! Recover the ordered support list by induction on the very same traversal used for the quantitative archive theorem. -/
set_option maxHeartbeats 900000 in
theorem ribbon (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, Bands.Tree γ h (part a j) j)
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e) :
    ∃ xs, Written n b₀ (walk e z b₀).1 xs ∧ Bands.Bundle γ a S (xs.map stamp) := by
  induction e generalizing z a p h S T b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [done (f.quiet t)]
      exact ⟨[],.empty _ _,.nil,by simp⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₂ := w j v
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      rw [step b]
      obtain ⟨xs,m₁,f₁⟩ := ih (b₀:=b₀) (u.inner a₀) j₀ (fun _ m => (t₂.at_child c a₀ m).1)
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (by omega)
      obtain ⟨ys,m₂,f₂⟩ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => w _ h.1) (fun _ h => q _ h.1) (by omega)
      obtain ⟨d₀,r₁⟩ := f₁.root t₂ c a₀
      refine ⟨_,(m₁.raise u).join m₂,?_⟩
      rw [List.map_append]
      exact Bands.Bundle.merge v d₀ r₁ f₂

theorem trace (t : ∀ i, TrueDepth (h i)) (e : ∀ i, i ∈ L ↔ a i ∈ L)
    (d : ∀ i ∉ L, (h i).2.1 = 0) (m : ∀ i, a (a i) = a i) (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k))
    (w : ∀ k ∈ centers a L, Bands.Tree γ h (part a k) k) :
    ∃ xs, Branched.Reduce.Stack n (extract z) xs ∧ Bands.Ribbon γ L (xs.map stamp) := by
  have f (k) (_ : k ∈ centers a L) : Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have l : a ⁻¹' centers a L = L := Set.ext fun i =>
    ⟨fun g => (e _).mpr g.1,fun b => ⟨(e _).mp b,m i⟩⟩
  have c : Covers z a p h (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m i⟩)
  obtain ⟨xs,g,r⟩ := ribbon (b₀:=start z) c y w f (Nat.lt_succ_self _)
  have j := g.length
  change 0+xs.length = (extract z).1 at j
  rw [Nat.zero_add] at j
  exact ⟨xs,⟨j.symm,g.has _ (.refl _)⟩,l ▸ r.list⟩

end NR53.Phys.Reader.Collect
