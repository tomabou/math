import NR15.Tier.UdSlots

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

variable {file' : Refill.File F} {t' : ℕ}

variable {p₀' : Pencil F} {S₀ : Outline F n} {Y₀' : (Fin n → F) →ₗ[F] (Fin n → F)}
  {V : Grid F}

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Release.Menu n} {H₀ : Set (Fin n)} {φ ξ : Fin n → Fin n}

def shifted (m : Menu n) (π q : Fin n → ℤ) : Menu n :=
  ⟨m.pair,fun j l a => ∃ k, m.cut j k a ∧ l = k + (q j - π j)⟩

theorem Payments.charge_on (p : Payments root Q P)
    (a : part root i = X) (h : k ∈ X) :
    Q k = stretch P i (Q i - P i) k := by
  have b : root k = i := show k ∈ part root i from a.symm ▸ h
  by_cases e : k = i
  · subst k;simp [stretch]
  have s := p k (by rwa [b])
  rw [b] at s
  rw [stretch,ite_eq_right (Ne.symm e)]
  omega

theorem Payments.magnitude (p : Payments root Q P)
    (a : part root i = X) (h : k ∈ X) : |Q i-P i| = |Q k-P k| := by
  have z := p.charge_on a h
  unfold stretch at z
  split at z
  · rename_i y; rw [y]
  have u : Q k - P k = -(Q i-P i) := by omega
  rw [u,abs_neg]

theorem Release.Approved.shifted (p : Payments root Q P)
    (u : Approved m root φ P σ X) :
    Approved (Veil.shifted m P Q) root φ Q σ X := by
  refine ⟨?_,?_⟩
  · intro j i a b c d e
    obtain ⟨s,g,f,t⟩ := u.pair j i a b c d e
    refine ⟨s,?_,f,t⟩
    by_cases w : i = j
    · rw [w];omega
    have y := p.charge_on e (show i ∈ ({j,i} : Set (Fin n)) by simp)
    rw [stretch,ite_eq_right (Ne.symm w)] at y
    omega
  intro j l a sub g z e
  obtain ⟨k,h,_⟩ := g
  obtain ⟨⟨u,v,w⟩,r,d⟩ := u.cut _ _ _ sub h z e
  refine ⟨⟨u,?_,w⟩,r,d⟩
  intro i s t c
  have f := p.charge_on e s
  have b := p.charge_on e c
  have g := v i s t c
  unfold stretch at f b
  split at f <;> split at b <;> omega

def Clearance (m : Menu n) (L : Set (Fin n)) (z : Cabinet F) (R : ℕ) :=
  ∀ j l a, m.cut j l a → ∃ i ∈ a.zone, i ∈ L ∧
    2*(R:ℤ) < l + Repair.length (piles n z i)

theorem Restored.shifted
    {w : Pencil F} (d : Dock z R (initial n z K) τ.root J w V C M)
    (q : Restored (invoice w.cabinet τ L G) (currentPin n z) (evalAt n z.1.1.1.2)
      (piles n z) K D (z',Z))
    (p : Payments τ.root (leafPrice n z') τ.base)
    (u : Serves m τ.root X) (b : Clearance m L z R) :
    Serves (Veil.shifted m τ.base (leafPrice n z')) τ.root X := by
  intro j t y
  rcases u j t y with w|⟨l,a,pos,c,h⟩
  · exact .inl w
  obtain ⟨i,g,e,v⟩ := b _ _ _ h
  have k := q.protectedAt i e
  have f := d.spent i
  let β := Repair.length (piles n w.cabinet i)
  change Reserve β (τ.base i) _ (leafPrice n z' i) ((Repair.length (piles n z i) : ℤ)-β) at k
  have m₀ := k.2.2
  rw [← p.magnitude c g] at m₀
  refine .inr ⟨l + (leafPrice n z' j - τ.base j),a,?_,c,l,h,rfl⟩
  unfold β at m₀
  have r := (abs_le.mp m₀).1
  rcases max_choice (0:ℤ) ((Repair.length (piles n z i):ℤ)-Repair.length (piles n w.cabinet i)-Repair.length (piles n w.cabinet i)) with u|u <;> rw [u] at r <;> omega

end NR53.Repair.Actual.Middle.Veil
