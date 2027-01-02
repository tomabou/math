import NR15.Flag.MZRules
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}

open Wedge.Spin.Crop
variable {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

theorem cut_back (g : UpperFrame e.toEmbedding c ξ) (i : ξ.Site l₀ β) :
    ∃ α, c.Site l₀ α ∧ Frame e.toEmbedding α β := by
  induction g with
  | real => exact i.elim
  | cut _ g =>
    obtain ⟨rfl,rfl⟩ := i
    exact ⟨_,⟨rfl,rfl⟩,g⟩
  | merge _ _ a b =>
    rcases i with i|i
    · obtain ⟨α,u,f⟩ := a i
      exact ⟨α,.inl u,f⟩
    · obtain ⟨α,u,f⟩ := b i
      exact ⟨α,.inr u,f⟩
  | rise _ _ a => exact a i

theorem zone_eq (g : UpperFrame e.toEmbedding c ξ) :
    ξ.zone = e ⁻¹' c.zone :=
  Set.ext fun _ => g.full.mem

theorem sites (g : UpperFrame e.toEmbedding c ξ) (v : Refill.Partners c.zone) :
    Refill.Partners ξ.zone := by
  intro i u
  obtain ⟨j,a,b⟩ := v (e i) (mt g.full.mem.mpr u)
  obtain ⟨j,rfl⟩ := e.surjective j
  exact ⟨j,mt g.full.mem.mp a,fun h => b (congrArg e h)⟩

theorem full_size (g : Frame e.toEmbedding α β) (h : ¬Fold.Tiny α.zone) :
    ¬Fold.Tiny β.zone := by
  rintro ⟨i,j,q⟩
  apply h
  refine ⟨e i,e j,Set.ext ?_⟩
  intro v
  obtain ⟨v,rfl⟩ := e.surjective v
  have z : v ∈ β.zone ↔ e v ∈ α.zone := g.mem
  rw [← z,q]
  simp

theorem strong (g : UpperFrame e.toEmbedding c ξ) (v : Weave.Strong c) :
    Weave.Strong ξ := by
  induction g with
  | real h => exact h.nodes.trans v
  | cut _ h => exact full_size h v
  | merge _ _ a b => exact ⟨a v.1,b v.2⟩
  | rise _ y a => exact ⟨a v.1,full_size y.full v.2⟩

theorem deep (g : UpperFrame e.toEmbedding c ξ)
    (v : Deep (big (Slice.sort N H lo) χ) c) :
    Deep (big (Slice.sort N H lo) (χ ∘ e)) ξ := by
  intro l α s
  obtain ⟨β,b,a⟩ := cut_back g s
  exact (big_equal (fun _ => a.mem)).mpr (v b)

namespace Trace
variable (w : Trace n χ κ η e D p₀ p₁)
include w

theorem allowance (i : Fin n) : Lobby.allowance η i.val = Lobby.allowance κ (e i).val := by
  unfold Lobby.allowance
  rw [w.count]
  refine sum_congr rfl ?_
  intro k a
  have h : has η i.val k = true ↔ has κ (e i).val k = true := w.zone (mem_range.mp a) i
  have x : (η.2.1.2 k).2.2.2.1 = (κ.2.1.2 k).2.2.2.1 := w.slots.time _ (mem_range.mp a)
  exact if_congr h (congrArg Int.toNat x) rfl

theorem margin (g : UpperFrame e.toEmbedding c ξ) (v : Margin c κ t) :
    Margin ξ η t := by
  intro l α s
  obtain ⟨β,b,a⟩ := cut_back g s
  obtain ⟨i,h,p⟩ := v l β b
  obtain ⟨j,rfl⟩ := e.surjective i
  exact ⟨j,a.mem.mpr h,by rwa [w.allowance]⟩

theorem subchain (g h : ℕ → Prop) (u : ∀ k < κ.1, h k ↔ g k) (m : ℕ) (a : m ≤ κ.1) :
    Filtered.chain (Reel.step n η) h m =
      (Filtered.chain (Reel.step n κ) g m).submatrix e e := by
  induction m with
  | zero =>
    ext i j
    simp [one_apply]
  | succ m ih =>
    have r : m < κ.1 := a
    by_cases t : g m
    · rw [taken ((u m r).mpr t),taken t,ih r.le,w.step r,submatrix_mul_equiv]
    rw [Filtered.skipped (mt (u m r).mp t),Filtered.skipped t,ih r.le]

variable {lit' : Mem Bool} {K : Matrix (Fin n) (Fin n) F}

theorem low (y : Bands.colors n lit' = Bands.colors n lit ∘ e) :
    Slice.lowTable η lit' N H lo (K.submatrix e e) =
      (Slice.lowTable κ lit N H lo K).submatrix e e := by
  unfold Slice.lowTable Slice.through
  have u (k) (v : k < κ.1) :
      (¬ Slice.heavy n η lit' (Slice.sort N H lo) k) ↔
      ¬ Slice.heavy n κ lit (Slice.sort N H lo) k :=
    not_congr (w.heavy v y _)
  rw [w.count,w.subchain _ _ u _ le_rfl,inv_submatrix_equiv,Repair.transport,Repair.transport,
    submatrix_mul_equiv,transpose_submatrix,submatrix_mul_equiv]

end Trace
end NR15.Flag.Macro.Migrate
