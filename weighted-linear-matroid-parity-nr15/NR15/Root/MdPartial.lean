import NR15.Root.MdWindowHalf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


variable {p : Index} {χ : Fin n → Bool} {V : Grid F} {e : Bool}


open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
variable {X : Grid F × Grid F} {s : Bool} {b₀ : Mem Bool}
  {D : Postorder.Split.Table} {p₀ : Mem ℕ}

def lane (s : Bool) (A K : Matrix (Fin n) (Fin n) F) :=
  if s then A*K else K*Aᵀ

def face (s : Bool) (K : Matrix (Fin n) (Fin n) F) :=
  if s then K else Kᵀ

def unpack (s : Bool) (n : ℕ) (p : Index) (X : Grid F × Grid F) :=
  unspool n p (if s then X else (Transmit.mirror (count p.1) n X.2,X.2))

namespace Correct
variable (h : Correct n p) (cl : ∀ i : Fin n, mask p.1 i.val = χ i)
include h cl
local notation "ρ" => h.renumber

theorem fed (v : Lined χ K V) :
    Half.Pane s (count p.1) n (face s (K.submatrix (ρ) (ρ))) (spool n p V) := by
  have b := h.spooled cl v
  cases s
  · exact b.snd
  exact b.fst

theorem take_lane
    (u : Half.Pane s (count p.1) n
      (A.submatrix (ρ) (ρ) * face s (K.submatrix (ρ) (ρ))) X) :
    Lined χ (lane s A K) (unpack s n p X) := by
  cases s
  · apply h.unspooled cl
    change Handoff.Table n _ (_ * _ᵀ) X.2 at u
    have y := Transmit.turn_table u
    rw [transpose_mul,transpose_transpose] at y
    rw [transpose_submatrix,submatrix_mul_equiv] at y
    have z₁ : ((K * Aᵀ).submatrix (ρ) (ρ))ᵀ =
        A.submatrix (ρ) (ρ) * (K.submatrix (ρ) (ρ))ᵀ := by
      rw [transpose_submatrix,transpose_mul,transpose_transpose,transpose_submatrix,submatrix_mul_equiv]
    refine ⟨y,?_⟩
    simp only [lane,Bool.false_eq_true,if_false,z₁]
    exact u
  intro i j r
  have y : ((ρ).symm i).val < count p.1 := (h.valid ((ρ).symm i).isLt).2.1.mp (by
    rw [h.numbered,Equiv.apply_symm_apply,cl,r])
  change Handoff.Table _ n (_ * K.submatrix (ρ) (ρ)) X.1 at u
  change unspool n p X i.val j.val = (A*K) i j
  rw [submatrix_mul_equiv] at u
  rw [unspool,tab_in _ _ i.isLt,half,h.located,rectangle_in _ y j.isLt,h.located,
    u _ _ y ((ρ).symm j).isLt,submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Correct

def line (s : Bool) (n H M : ℕ) (m : Mem Bool) (κ : Replace.Packet F) (e : Bool) (V : Grid F) :=
  let p := index n m
  unpack s n p (Half.sweepAll n (count p.1) H M (convert n p κ) e (spool n p V))

theorem Stage.partial_move (h : Stage n N H M m κ) (v : Lined (fun i => m i.val) K V) :
    Lined (fun i => m i.val) (lane s (drive e (Spur.series (Reel.step n κ) κ.1)) K)
      (line s n H M m κ e V) := by
  have z := sorted n m
  have w := Half.sent (o:=s) (e:=e) h.ordered (z.fed (fun _ => rfl) v)
  rw [z.drive_eq h.laws] at w
  exact z.take_lane (fun _ => rfl) w

def spanLane (s : Bool) (n H : ℕ) (b₀ : Mem Bool) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) :=
  let p := index n b₀
  unpack s n p (Half.advance n (count p.1) H (convert n p κ)
    D (addresses n p p₀) (marks n p m) e (spool n p V))

theorem Calm.partial_move (h : Calm n N H M Q b₀ κ D p₀ μ m)
    (v : Lined (fun i => b₀ i.val) K V) :
    Lined (fun i => b₀ i.val) (lane s (drive e (Shoal.charged κ μ)) K)
      (spanLane s n H b₀ κ D p₀ m e V) := by
  have z := sorted n b₀
  obtain ⟨W,g,_⟩ := h.given
  have w := Half.given (o:=s) g e (z.fed (fun _ => rfl) v)
  have y : drive e (Shoal.charged (convert n (index n b₀) κ) (μ ∘ z.renumber)) =
      (drive e (Shoal.charged κ μ)).submatrix z.renumber z.renumber := by
    have q : (convert n (index n b₀) κ).1 = κ.1 := rfl
    rw [Shoal.charged,Shoal.charged,q,z.marked_eq h.addr μ _ le_rfl]
    cases e <;> simp [drive]
  rw [y] at w
  exact z.take_lane (fun _ => rfl) w

theorem pay_unpack (s : Bool) (a : ι → ℕ × Index × Grid F × Grid F) (h : Budget S)
    (t : ∀ i, Room (a i).1 (count (a i).2.1.1) (S i)) :
    Paid F a (fun i => unpack s (a i).1 (a i).2.1 (a i).2.2) S := by
  cases s
  · have p : Paid F a a S := Paid.input
    have v := Transmit.pay_mirror h p.snd.fst.fst.fst.fst.fst p.fst p.snd.snd.snd
      (fun i => ⟨(t i).2.1,(t i).1,(t i).2.2⟩)
    exact (p.fst.pair (p.snd.fst.pair (v.pair p.snd.snd.snd))).seq (pay_unspool _ h t)
  exact pay_unspool _ h t

variable {a₀ : ι → Replace.Packet F}
  {M₀ n₀ h₀ N₀ : ι → ℕ} {l₀ : ι → Mem Bool}

theorem paid_line (s : Bool) (δ₀ : 0 < δ)
    (z : ∀ i, Legal (n₀ i) (N₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i))
    (e : ι → Bool) (V : ι → Grid F) :
    Paid F (fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (e i) (V i))
      (fun i => line s (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (e i) (V i))
      (fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)) := by
  let T := fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)
  let A := fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (e i) (V i)
  have b : Budget T := fun i => (z i).admit.large δ₀.le
  have r := Paid.input (F:=F) (a:=A) (T:=T)
  have y := (r.fst.fst.pair r.snd.fst).seq
    (pay_index _ b (fun i => ((z i).grid δ₀.le).1))
  have g := (r.fst.fst.pair (y.pair r.snd.snd.fst)).seq (pay_convert _ b
    (fun i => (z i).positive) (fun i => (z i).sheets δ₀.le))
  have v := (r.fst.fst.pair (y.pair r.snd.snd.snd.snd)).seq
    (pay_spool _ b (fun i => (z i).grid δ₀.le))
  have t := (((r.fst.fst.pair y.fst.fst.fst.fst).pair r.fst.snd.fst).pair
    ((g.pair r.fst.snd.snd).pair (r.snd.snd.snd.fst.pair v))).seq
    (Perch.paid_one_side δ₀ (fun i => (z i).admit) e _)
  exact (r.fst.fst.pair (y.pair t)).seq (pay_unpack s _ b (fun i => (z i).grid δ₀.le))

end NR15.Root.Match
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H M Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}



variable {b₀ : ι → Mem Bool} {m₀ : Mem Bool}
local notation "φ" => convert n (index n m₀) κ

def runLane (n : ℕ) (p : Index) (H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (q : ℕ) :=
  Half.source n (Compact.count p.1) H (convert n p κ) D (addresses n p p₀) (marks n p m) e q

theorem pay_partial (δ₀ : 0 < δ)
    (z : ∀ i, Valid (n₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (b₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (q₀ : ι → ℕ) (U : ι → Grid F × Grid F) :
    Paid F (fun i => (package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i))
      (fun i => runLane (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i) (e i) (q₀ i) (U i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let X := fun i => (package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i)
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let L := fun i => layers (n₀ i) (f i) (a i) (g i) (q₀ i)
  let Y := fun i => ((n₀ i,f i),L i,p i)
  have u : Budget T := fun i => (z i).permit.budget δ₀.le
  have t := Paid.input (F:=F) (a:=X) (T:=T)
  have k := t.fst.snd.fst.fst
  have r := t.fst.fst.fst.fst.pair k.fst
  have l := (((r.pair t.fst.snd.fst.snd).pair k.snd.fst).pair t.snd.fst).seq (pay_layers δ₀.le z q₀)
  have h : Paid F X Y T := r.pair (l.pair k.snd.snd)
  have w (i) := (z i).route (q₀ i)
  have box (i) : Room (n₀ i) (L i).1 (T i) := by
    have g := Scale.widths (w i)
    have l : (L i).1 ≤ h₀ i*h₀ i := g.tall
    have b := box_le (u:=T i) (Nat.mul_pos g.positive g.positive)
      (z i).permit.pos l g.cols (by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left ((base_nat le_rfl).trans (base_le _))
          (by positivity)).trans ((z i).permit.ceiling δ₀.le))
    exact ⟨b.2.1,b.1,b.2.2⟩
  have c := h.seq (pay_compact Y u (fun i => ⟨(box i).2.1,(box i).1,(box i).2.2⟩))
  have g := t.fst.fst.fst
  have b := (g.fst.pair (g.snd.pair c)).seq
    (pay_convert _ u (fun i => by
      obtain ⟨s,_⟩ := z i
      exact NeZero.pos (n₀ i)) box)
  have H := (g.fst.pair g.snd.fst.fst.fst.fst).pair t.fst.fst.snd
  apply Paid.congr (((H.pair (b.pair t.fst.snd.snd)).pair t.snd.snd).seq
    (Scale.paid_singular δ₀ w e U))
  intro i
  obtain ⟨s,_,h⟩ := z i
  unfold runLane Half.source
  rw [h.band_eq]

/-- A complete compressed forward or inverse product on the two thin
views, including the reduction to single-level pivot runs. -/
theorem pay_half (δ₀ : 0 < δ)
    (u : ∀ i, Valid (n₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (b₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => (package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i),e i,X i))
      (fun i => Half.advance (n₀ i) (Compact.count (index (n₀ i) (b₀ i)).1) (h₀ i)
        (convert (n₀ i) (index (n₀ i) (b₀ i)) (f i)) (a i)
        (addresses (n₀ i) (index (n₀ i) (b₀ i)) (p i))
        (marks (n₀ i) (index (n₀ i) (b₀ i)) (g i)) (e i) (X i))
      (fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)
  let W := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let l := fun i => logFactor (n₀ i)+1
  let c := fun i => package (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i)
  let z₀ := fun i => (c i,e i,X i)
  let z := fun i => ((l i,c i,e i),X i)
  let r := fun i t => Height.pos (e i) (l i) t
  let state := fun i => scan (X i) fun t =>
    runLane (n₀ i) (index (n₀ i) (b₀ i)) (h₀ i) (f i) (a i) (p i) (g i) (e i) (r i t)
  have w : Budget W := fun i => (u i).permit.budget δ₀.le
  have q : Budget T := fun i => (w i).trans ((u i).permit.whole δ₀.le)
  have k := Paid.input (F:=F) (a:=z₀) (T:=T)
  have t := pay_limit k.fst.fst.fst.fst q (fun i =>
    (base_log (u i).permit.space.cols).trans ((base_le _).trans
      (((u i).permit.cost δ₀.le).trans ((u i).permit.whole δ₀.le))))
  apply ((t.pair (k.fst.pair k.snd.fst)).pair k.snd.snd).seq
  refine Paid.loop (a:=z) (n:=l) (s:=state) q w 1 (fun i => ?_) Paid.input.fst.fst Paid.input.snd ?_
  · simpa only [Nat.cast_one,one_mul] using (u i).permit.outer δ₀.le
  let A := fun i : Tick l => ((z i.1,i.2.val),state i.1 i.2.val)
  let V := fun i : Tick l => W i.1
  have u₁ : Budget V := fun i => w i.1
  have w₁ := Paid.input (F:=F) (a:=A) (T:=V)
  have v := w₁.fst.fst.fst.snd
  have m₁ := w₁.fst.fst.fst.fst
  have d := pay_pos v.snd m₁ w₁.fst.snd u₁
  exact (v.fst.pair (d.pair (v.snd.pair w₁.snd))).seq (pay_partial (ι:=Tick l) δ₀
    (fun i => u i.1) (fun i => e i.1)
    (fun i => r i.1 i.2.val) (fun i => state i.1 i.2.val))



theorem paid_spanLane (s : Bool) (δ₀ : 0 < δ)
    (u : ∀ i, Valid (n₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (b₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (V : ι → Grid F) :
    Paid F (fun i => request (n₀ i) (h₀ i) (b₀ i) (f i) (a i) (p i) (g i) (e i) (V i))
      (fun i => spanLane s (n₀ i) (h₀ i) (b₀ i) (f i) (a i) (p i) (g i) (e i) (V i))
      (fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let A := fun i => request (n₀ i) (h₀ i) (b₀ i) (f i) (a i) (p i) (g i) (e i) (V i)
  let T := fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)
  have b : Budget T := fun i => ((u i).permit.budget δ₀.le).trans ((u i).permit.whole δ₀.le)
  have d (i) := (u i).allowance δ₀.le
  have r := Paid.input (F:=F) (a:=A) (T:=T)
  have y := (r.fst.fst.fst.pair r.fst.snd).seq (pay_index _ b (fun i => (d i).1))
  have t := r.fst.fst.fst.pair y
  have v := (r.fst.fst.fst.pair (y.pair r.snd.snd.snd)).seq
    (pay_spool _ b d)
  have g : Fixed F (fun x : ((ℕ × Index) × Mem Bool) × ℕ =>
    x.1.2 (entry x.1.1.2 x.2)) := by circuit
  have m := (t.pair r.snd.fst.snd).seq (Fixed.left.fst.payTab (.bit false) g _ b
    (fun i => (d i).1))
  have w := (((t.pair r.fst.fst.snd).pair (r.snd.fst.pair m)).pair
    (r.snd.snd.fst.pair v)).seq (pay_half δ₀ u e _)
  exact (r.fst.fst.fst.pair (y.pair w)).seq (pay_unpack s _ b d)

end NR15.Root.Match
