import NR15.Tier.SuBook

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

theorem one_slot (e : Taped (orderTag n κ).Known b o α π P Q Y A)
    (a : o ≤ j) (l : j < o+α.nodes) (h : i ∈ Peel.zone n κ j) (g : k ∈ Peel.zone n κ j) :
    i ∈ α.zone ∧ α.together i k := by
  induction e with
  | void | pair => simp only [Structure.nodes] at l; omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ x y =>
    rw [Structure.nodes,← Nat.add_assoc] at l
    rcases lt_or_ge j (o+α.nodes) with t|t
    · exact ⟨.inl (x a t).1,.inl (x a t).2⟩
    exact ⟨.inr (y t l).1,.inr (y t l).2⟩
  | @raise o α _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d x =>
    rw [Structure.nodes,← Nat.add_assoc] at l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with t|t
    · subst j
      exact ⟨(d.area i).mp h,(d.area i).mp h,(d.area k).mp g⟩
    have u := x a t
    exact ⟨u.1,u.1,(Structure.member u.2).2⟩
  | adjust _ _ _ x => exact x a l

theorem slot_of {vs : List (Fold.Slip F (Fin n))} {a : Bands.Stamp n}
    (q : Fold.Read (orderTag n κ) 0 vs) (d : a ∈ vs.map Bands.stamp) :
    ∃ j < κ.1, Peel.zone n κ j = a.1 := by
  induction vs with
  | nil => simp at d
  | cons t vs ih =>
    rw [Fold.Read,Nat.zero_add,Reduce.has_note] at q
    rw [List.map_cons,List.mem_cons] at d
    rcases d with rfl|d
    · exact ⟨_,q.1.1,(ranked q.1.2).area⟩
    exact ih q.2 d

def SmallAll (z : Cabinet F) (x : Tableau F) (X : Set (Fin n)) (h : ℕ) : Prop :=
  ∀ i ∈ X, (Bands.rows (colors n x.1.2.1) {j | currentPin n z j = currentPin n z i}).card ≤ h

theorem in_rows (R : Set (Fin n)) (q : Fin n → Bool) (i : Fin n) : i ∈ Bands.rows q R ↔ i ∈ R ∧ q i = true := by simp [Bands.rows]

theorem Extracted.short (a : Extracted z μ X root J M α Y A) (v : SmallAll z x X h) :
    Stature n (colors n x.1.2.1) h 0 (bundle z μ) := by
  intro vs q i
  rw [Nat.le_zero,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro u t
  obtain ⟨j,l,d⟩ := slot_of q.2 t
  rw [tallAt,decide_eq_true_eq]
  rintro ⟨h₁,h₂⟩
  rw [← d] at h₁ h₂
  rw [a.count] at l
  have g (k : Fin n) := one_slot (k:=k) (j:=j) a.kept.taped (Nat.zero_le _) (by simpa using l) h₁
  refine h₂.not_ge ((Finset.card_le_card ?_).trans (v i (a.zone ▸ (g i h₁).1)))
  intro k b
  rw [Bands.rows,Finset.mem_filter] at b
  rw [in_rows]
  exact ⟨((a.keyed i (g k b.2.1).1 k).mp (g k b.2.1).2).symm,b.2.2⟩

theorem traced_count {vs : List (Fold.Slip F (Fin n))} {p : Pile F}
    (v : Collect.Balance.Traced i p vs) : p.2.1 ≤ vs.length := by
  induction v with
  | nil u => exact u.le
  | out _ _ t => exact t.trans (Nat.le_succ _)
  | hit _ _ _ _ _ _ t =>
    simp only [Pile.pop] at t
    rw [List.length_cons]
    omega

theorem Accept.log (v : Accept n L₀ x) (y : 10*n+1 ≤ N) :
    logFactor (Roll.depth L₀) ≤ 8 * logFactor N := by
  obtain ⟨vs,w,g⟩ := Collect.Balance.trace v.good
  have a : Roll.depth L₀ ≤ N*N := by
    rw [Roll.depth,v.good.size,totalN]
    have c : vs.length ≤ 10*n := w.1 ▸ v.count
    calc
      _ ≤ ∑ _ : Fin n, N := Finset.sum_le_sum fun i _ =>
        (traced_count (g i)).trans (by omega)
      _ = n*N := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have p : N+2 < 2^(logFactor N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have b : Roll.depth L₀ + 2 < 2^((logFactor N+1)+(logFactor N+1)) := by
    rw [pow_add]
    exact lt_trans (show Roll.depth L₀ + 2 < (N+2)*(N+2) by nlinarith)
      (Nat.mul_lt_mul_of_lt_of_lt p p)
  have d := Nat.log_lt_of_lt_pow (by omega : Roll.depth L₀ + 2 ≠ 0) b
  change logFactor (Roll.depth L₀) < _ at d
  have u := logFactor_pos N
  omega

end NR53.Repair.Actual.Middle.Veil
