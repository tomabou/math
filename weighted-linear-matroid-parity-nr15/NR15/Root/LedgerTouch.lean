import NR15.Root.LedgerM1

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

abbrev Faces := Mem Bool × Mem ℕ × Mem ℕ

def touch (f : Faces) (q : Stack) (a : Mem F) :=
  Board.paintAll (fun i => (true,f.2.2 (q.2 i),a (q.2 i+1))) (fun _ => 0) q.1

def offer (f : Faces) (q s : Stack) (u : Sheet F) (z : Vault.Product F) (i : ℕ) :=
  if f.1 i then touch f q (sumAt s u (z.2.1 (f.2.1 i))) else fun _ => 0

def write (f : Faces) (q s : Stack) (u : Sheet F) (z : Vault.Product F) (n : ℕ) :=
  tab (fun _ => 0) n (offer f q s u z)

structure Physical (id : I → ℕ) (S : Finset I) (e : ℕ → Role I F)
    (H : Finset ℕ) (r : ℕ → ℕ) (f : Faces) (n : ℕ) : Prop where
  real : ∀ i ∈ H, out e i ∈ S
  fits : ∀ i ∈ H, r i < n
  flags : ∀ i ∈ H, f.1 (r i) = true
  values : ∀ i ∈ H, f.2.1 (r i) = id (out e i)
  blank : ∀ i ∈ H, r i ≠ i → f.1 i = false
  pulse : ∀ i ∈ H, f.2.2 i = r i

variable {f₀ : Faces} {r₀ : ℕ → ℕ}
    (h₀ : Physical id S e H r₀ f₀ n) (y₀ : Stack.Lists q P)
    (b₀ : P ⊆ H)
include h₀ y₀ b₀

theorem Physical.touch_at (a : Mem F) (p : j ∈ P) (inj : Set.InjOn r₀ P) :
    touch f₀ q a (r₀ j) = a (j+1) := by
  apply Board.paint_hit
  · intro i u _ t
    change f₀.2.2 (q.2 i) = _ at t
    have d := y₀.get u
    rw [h₀.pulse _ (b₀ d)] at t
    change a (q.2 i+1) = _
    rw [inj d p t]
  obtain ⟨i,b,c⟩ := y₀.exists p
  exact .inr ⟨i,b,rfl,by simp only [c,h₀.pulse _ (b₀ p)]⟩

theorem Physical.touch_off (a : Mem F) (p : j ∈ P) (u : r₀ j ≠ j)
    (d : Pipe.Places H V r₀) : touch f₀ q a j = 0 := by
  apply Board.paint_hit _ (.inl rfl)
  intro i q₁ _ a
  have v := b₀ (y₀.get q₁)
  change f₀.2.2 (q.2 i) = j at a
  rw [h₀.pulse _ v] at a
  by_cases b : r₀ (q.2 i) = q.2 i
  · exact (u (by rw [←a,b,b])).elim
  exact (d.free _ v b (a.symm ▸ b₀ p)).elim

variable {φ₁ : Fin s.1 ≃ ↥(mass e t P)}
variable (w : Shows id P (chosen e) (mass e t P) (weight e) u₁)
    (r₁ : Represents id K S (mass e t P) s φ₁ z₀)
include w r₁

theorem Physical.written (j₁ : J ⊆ H) (inj : Set.InjOn r₀ P) (d : Pipe.Places H V r₀) :
    Written P J r₀ (echo K e t P) (write f₀ q s u₁ z₀ n) := by
  refine ⟨?_,?_,?_⟩
  · intro i m j p
    have x := j₁ m
    rw [write,tab_in _ _ (h₀.fits _ x),offer,ite_eq_left (h₀.flags _ x),h₀.values _ x,
      h₀.touch_at y₀ b₀ _ p inj,w.project r₁ p (h₀.real _ x)]
  · intro i m j p u
    have x := j₁ m
    rw [write,tab_in _ _ (h₀.fits _ x),offer,ite_eq_left (h₀.flags _ x),
      h₀.touch_off y₀ b₀ _ p u d]
  intro i m u k _
  have x := j₁ m
  rw [write,tab_in _ _ ((d.late _ x).trans_lt (h₀.fits _ x)),offer,
    h₀.blank _ x u,ite_eq_right Bool.false_ne_true]

omit h₀ y₀ b₀ w r₁ in
theorem unique_keys (z : Ok K h ρ T U R V e t P) (p : P ⊆ H)
    (d : Keys V H e r₀ α₀) : Set.InjOn r₀ P := by
  intro i m j u a
  by_contra x
  have v := d.hits i (p m) j (p u) x a
  exact disjoint_left.mp (z.apart_at _ m _ u x) (z.atPin (z.best.sub m))
    (v.2.2 ▸ z.atPin (z.best.sub m))

end NR15.Root.Ledger
