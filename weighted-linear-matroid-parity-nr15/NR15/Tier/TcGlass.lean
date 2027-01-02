import NR15.Tier.TbGlass
import NR15.Flag.Watch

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
variable {o₀ : ι → Raise.Done F}

variable {Q₀ R₀ : ι → ℕ} {Z₀ : ι → Grid F}


def group (g : Fin n → Fin n) (i : Fin n) :=
  Finset.univ.filter (fun j => g j = g i)

def SizedBy (X : Set (Fin n)) (g : Fin n → Fin n) (side : Fin n → Bool)
    (h l : ℕ) :=
  ∀ i ∈ X, (Bands.rows side {j | g j = g i}).card ≤ h ∧ (group g i).card ≤ l

theorem SizedBy.monotone (a : SizedBy X g side h l)
    (t : Contained g β) (b : β.zone = X)
    (r : Kept (orderTag n κ).Known true 0 β π Q (Branched.signs side) Y B)
    (u : κ.1 = β.nodes) (v : h*l ≤ N)
    (e : ∀ i : Fin n, μ i.val = side i) :
    Slice.Small n N κ μ (fun _ => True) := by
  intro j w _
  let i := Old.pin n κ j
  have y : i ∈ Peel.zone n κ j :=
    (Needles.straight (raw_kept r id) (raw_ripe β) (u.trans (raw_nodes _).symm)).1.pivot j w
  have x (k : Fin n) := one_slot (j:=j) (k:=k) r.taped (Nat.zero_le _)
    (by rw [zero_add,← u];exact w) y
  have p : i ∈ X := b ▸ (x i y).1
  have c (k : Fin n) (d : k ∈ Peel.zone n κ j) : g k = g i := (t _ _ (x k d).2).symm
  dsimp only [Slice.side]
  rw [Watch.cardinal,Watch.cardinal]
  refine (Nat.mul_le_mul ((Finset.card_le_card ?_).trans (a i p).1)
    ((Finset.card_le_card ?_).trans (a i p).2)).trans v
  · intro k z
    rw [Watch.decode,Finset.mem_filter,Slice.red,Bool.and_eq_true,e] at z
    rw [in_rows]
    exact ⟨c k z.2.2,z.2.1⟩
  intro k z
  rw [Watch.decode,Finset.mem_filter] at z
  exact Finset.mem_filter.mpr ⟨z.1,c k z.2⟩

def panelTime (N H : ℕ) := (((H*H:ℕ):ℝ)+2)*Merge.price N

theorem Dossier.budgeted (e : Dossier n d out β Q B O)
    (a : SizedBy X g (Branched.rowBits n d) h l)
    (t : Contained g β) (b : β.zone = X)
    (v : h*l ≤ N) (size : n+out.2.1.1 ≤ N)
    (y : d + out.2.2.1.1 ≤ H*H) (s : H*H ≤ N) :
    Budgeted n d N out (panelTime N H) (logFactor N) := by
  obtain ⟨_,r⟩ := e.kept
  have z := e.raw
  have c : (fun i : Fin n => out.1.1.2.1 i.val) = Branched.rowBits n d := funext e.chart.color
  refine ⟨⟨inferInstance,fun _ => True,?_,e.all,by omega,by omega,
      a.monotone t b r e.count v e.chart.color⟩,
    fun labels => Glass.Pack.check (n:=n) _ rfl z,logFactor_mono (by omega),?_,?_⟩
  · rw [c];exact z
  · refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact (Nat.cast_le.mpr (show out.2.2.1.1 ≤ H*H by omega)).trans
        (le_add_of_nonneg_right (by norm_num))
    exact (Nat.cast_le.mpr (Nat.le_succ (N+1))).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  intro labels
  change ((d:ℝ)+out.2.2.1.1+2)*Merge.price (n+out.2.1.1) ≤ _
  have m : Merge.price (n+out.2.1.1) ≤ Merge.price N :=
    mul_le_mul (Nat.cast_le.mpr (Nat.add_le_add_right size _))
      (add_le_add_left (Nat.cast_le.mpr (logFactor_mono size)) _) (by positivity) (by positivity)
  exact mul_le_mul (add_le_add_left (by exact_mod_cast y : (d:ℝ)+out.2.2.1.1 ≤ (↑(H*H:ℕ):ℝ)) _)
    m (zero_le_one.trans (Merge.floor _)) (by positivity)

end NR53.Repair.Actual.Middle.Veil
