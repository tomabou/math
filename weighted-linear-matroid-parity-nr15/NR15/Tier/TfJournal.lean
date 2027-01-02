import NR15.Tier.TeJournal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period


set_option maxHeartbeats 900000 in
theorem assemble {m₀ : Menu n} (o : ∀ i, s i % 2 = 1) (pos : 0 < t)
    (w : ∀ i ∈ L, p i = stretch d.price j t i) (l : j ∈ L)
    (c : Phys.Children A root j L d u v) (r : d.Inside s j L P)
    (e : Realizes (stretch d.price j t) s P (stars F j L))
    (m : Ledger m₀ root d.pin π d.price s L (Join d.parts (centers d.pin L)) (blocked d.pin A) v b₀ b₁)
    (h : ∀ i ∈ L, a i = j)
    (store : ∀ (ω : Replace.Packet F), Prefix (Collect.push z b₁) ω → ∀ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F),
      (Branched.orderTag n ω).Known b₁.1 L π d.price s t j (vector j d L) B) :
    Ledger m₀ root a π p s L P A u b₀ (Collect.push z b₁) := by
  obtain ⟨v₀,α,Q,B,y₀,rfl,k,f,_,k₀,q,x⟩ := m
  have b := (k₀ b₁ (.refl _)).taped.built
  have v : 0 < (t:ℤ) := by exact_mod_cast pos
  have y := wall_law r
  have g := approved r
  have u₀ := earlier_span o y g v b.good.sound (same_local b.good.located q r) e
  have e₀ := Prefix.append z b₁
  refine ⟨v₀.trans e₀,.rise t α,Spin.installed Q d.price (wall d α.zone) j (vector j d α.zone),_,?_,rfl,.rise k,?_,fun _ g _ t _ => ⟨g,t⟩,?_,?_,local_sample c r x l⟩
  · rw [Upper.nodes,← Nat.add_assoc,y₀]
    rfl
  · intro i j m
    exact (h i m.1).trans (h j m.2).symm
  · intro ω t₁
    have r₀ : Upper.Kept (Branched.orderTag n ω).Known false b₀.1 (.rise t α) root π
        (stretch d.price j t) s (installed Q d.price (wall d α.zone) j (vector j d α.zone))
        (B.trans (liftAt (wall d α.zone) j (vector j d α.zone) (pinned r l))) := by
      refine .raise (k₀ _ (e₀.trans t₁)) v l g y (fun _ g => wall_miss g) ?_
        (fun _ w => ite_eq_right w) (by simp)
        (fun _ l => installed_valid o y g b.good.sound u₀ l) ?_
      · intro i k t
        have z : i ∈ α.zone ∧ k ∈ α.zone := Structure.member t
        rw [wall_at z.1 z.2,r.distinct _ z.1 _ z.2 (f _ _ t)]
      · rw [y₀]
        exact store _ t₁ _
    exact .adjust r₀ o (fun i v => ⟨rfl,(w i v).symm,rfl,rfl⟩)
  intro w x
  exact (installed_raw w x).trans (same_local b.good.located q r w x).symm



/-! Correctness by induction on fuel. The linear term counts each positive node exactly once, including equal consecutive supports. -/
set_option maxHeartbeats 900000 in
theorem records (m₀ : Serves m root X) (o : ∀ i, s i % 2 = 1)
    (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, Tree A root h j (part a j) u)
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e) (x₀ : a ⁻¹' S ⊆ X)
    (base : ∀ j ∈ S, ∀ i ∈ part a j, savedName (h i) j.val 0 = (root i).val) :
    Ledger m root a π p s (a ⁻¹' S) (Join T S) (blocked a A) u b₀ (Collect.walk e z b₀).1 ∧
      (Collect.walk e z b₀).2 + b₀.1*(2*n+8) = (Collect.walk e z b₀).1.1*(2*n+8)+n+3 := by
  induction e generalizing z a p h S T u b₀ with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [Collect.done (f.quiet t)]
      exact ⟨quiet m₀ o g w q t x₀ (fun i t => base _ t i rfl),by simp only [f.size];omega⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₁ := (g j v).real o
    have t₂ := w j v
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      obtain ⟨w',v'⟩ := t₂.opened c a₀
      rw [Collect.step b]
      have p₀ := u.inner a₀
      have base' (k) (b : k ∈ centers d.pin (part a j)) (i) (r : i ∈ d.cell k) :
          savedName (d.old i) k.val 0 = (root i).val := by
        have g := a₀.subset _ b r
        exact (bottom_before c g r).symm.trans (base j v i g)
      obtain ⟨f₁,m₁⟩ := ih (b₀:=b₀) p₀ j₀ v'.trees
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (by omega) (by
          rw [cells a₀]
          intro k h
          exact x₀ (show a k ∈ S by rw [show a k = a i from h];exact v)) base'
      rw [cells a₀] at f₁
      have r₁ := Release.assemble (a:=a) (z:=z) o h₁ r₀ x v' a₀ (z₀ _ h₁) f₁
        (fun _ v => v) (fun _ h _ => u.entry h)
      obtain ⟨f₂,m₂⟩ := ih (b₀:=Collect.push z (Collect.walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => w _ h.1) (fun _ h => q _ h.1) (by omega)
        (fun _ h => x₀ h.1) (fun _ h => base _ h.1)
      refine ⟨Ledger.next o v t₁ r₁ f₂,?_⟩
      dsimp only
      rw [f.size]
      have t₄ (y : Replace.Packet F) : (Collect.push z y).1 * (2*n+8) = y.1*(2*n+8) + (2*n+8) :=
        Nat.succ_mul _ _
      rw [t₄] at m₂
      omega


end Release
end NR53.Repair.Actual.Middle.Veil
