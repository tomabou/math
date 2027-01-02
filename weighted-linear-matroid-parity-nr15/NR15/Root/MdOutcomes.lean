import NR15.Root.MdValidated
import NR15.Root.MdSpare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}


open NR15.Laurel NR15.Root.Weave NR53.Postorder NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid NR53.Branched.UpperFile
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Phys NR53.Wedge.Recover NR53.Branched.Restitch
section
variable {z : Wave F} [NeZero z.width]
  {r ρ φ : Fin z.width → Fin z.width} {d : Upper (Fin z.width)}
  {π₀ τ q : Fin z.width → ℤ} {δ : Fin z.width → Bool}
  {Δ₀ : Set (Fin z.width)} {Z₀ W : List (Fin z.width)} {w b₀ : ℤ}
  {T T₁ : FamilyOut F (Fin z.width)}
  {M C B : Form F (Fin z.width → F)}
  {E E₁ : Ext F (Fin z.width → F) ≃ₗ[F] Ext F (Fin z.width → F)}
  {t₀ y₀ : Ext F (Fin z.width → F)}

open NR15.Root.Slice NR15.Root.Tidy Matrix
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair.Actual.Forest NR53.Contacts.Remap
open NR53.Postorder.Split
variable {N H a R₀ M₀ P₀ Q₀ d₀ : ℕ}
  {D D₁ : Postorder.Split.Table} {p₀ p₁ : Mem ℕ}
  {V V₀ V₁ : Grid F} {r₁ : Fin z.width → Fin z.width}
local notation "J₀" => Z₀++W
local notation "K₀" => Spin.physical (forestForm M E)
local notation "K₁" => Spin.physical (forestForm C E₁)
local notation "χ₀" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Wave.board z)) (Fin.val i)
local notation "χ₁" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Prod.fst (Prod.fst (Prod.fst (Wave.answer z))))) (Fin.val i)
local notation "ν₀" => Wave.old z
local notation "ν₁" => Prod.snd (Prod.fst (Wave.answer z))


open NR15.Root.Needles NR15.Tier.Track Finset
variable {s₀ l₀ e₀ : ℕ} {β : ℤ} {μ : Replace.Packet F}


open NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Front (Pile)
open NR53.Phys.Reader.Collect NR53.Branched.Rescan.Period NR15.Flag.Panel
open NR53.Branched.Restitch NR53.Postorder.Job

structure Stored (n : ℕ) [NeZero n] (d : Upper (Fin n)) (π₀ : Fin n → ℤ)
    (δ : Fin n → Bool) (μ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (bits : Mem Bool) : Prop where
  strong : Strong d
  pair : Partners d.zone
  rated : Weave.Rated n μ d.zone π₀
  cpt : Bands.Compact n bits μ
  pad : Padded n μ
  short : Coat.Short δ μ
  bound : Bound n δ μ D p₀
  close : Nearby δ μ D
  window : Windowed δ μ D

theorem padded (j : Postorder.Job F) (u : Padded n j.1) : Padded n j.refreshed := by
  intro o b i l
  have c : o < j.count := b
  change (j.newFlags o).2.2.2.2 i = false
  rw [Job.newFlags,tab_in _ _ c,Job.actions,tab_in _ _ c]
  exact u o b i l

theorem packet (s : Splice.Sound z.width (z.old,D,p₀)) : z.job.1 = z.old := by
  change boundPacket z.width z.old = _
  unfold boundPacket
  rw [← show z.old.2.1.1 = z.width from s.width]

theorem played (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (g : Upper.Installed (z.job.session (Equiv.refl (Fin z.width))) d ρ φ π₀ τ (signs δ) E M w b₀ t₀ Z₀ W q T₁ E₁ C B)
    (y : Exactly Δ₀ d.zone Z₀) :
    Played (orderTag z.width z.answer.1.2) d.zone (twist (J₀) π₀) := by
  have u₀ : Upper.Attached z.job (Equiv.refl (Fin z.width)) true d ρ π₀ τ (signs δ) T E M Δ₀ :=
    e.attached
  refine ⟨z.job,Equiv.refl (Fin z.width),rfl,?_,?_⟩
  · intro i h
    have a : i ∉ W := fun r => e.outside i r h
    erw [u₀.readable.initial d.zone i h]
    unfold twist
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    exact (show i ∈ J₀ ↔ i ∈ Δ₀ from List.mem_append.trans ((or_iff_left a).trans
      ((y i).trans (and_iff_right h)))).symm
  intro k s
  exact shown_upper g.saved.taped (Nat.zero_le _) (by rwa [zero_add,← u₀.length])

set_option maxHeartbeats 1600000 in
theorem step (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (h₀ : T w b₀ t₀ y₀) (a : w+weight τ W = 0)
    (h : vac (M.C (term F W.reverse * t₀)) ≠ 0) (ch : Chose Δ₀ d.zone E t₀)
    (o : Wave.Next z d r₁ φ (twist (J₀) π₀) q (switched δ (J₀)) T₁ E₁ C B)
    (g : Upper.Installed (z.job.session (Equiv.refl (Fin z.width))) d ρ φ π₀ τ (signs δ) E M w b₀ t₀ Z₀ W q T₁ E₁ C B)
    (scope : ∀ i ∉ d.zone, r₁ i = i)
    (c : Stored z.width d π₀ δ z.old D p₀ z.board.2.1) :
    Wave.Eligible z (supplyAt z D p₀) (D.1+1) Z₀ ∧
    Weave.Shadow δ z.old (switched δ (J₀)) z.answer.1.2 ∧
    Stored z.width d (twist (J₀) π₀) (switched δ (J₀)) z.answer.1.2
      z.notes z.mapAt z.answer.1.1.1.2.1 := by
  have s := c.strong.ripe
  have u := g.reversal.nodup.of_append_left
  have m (i : Fin z.width) : i ∈ Z₀ ↔ i ∈ Δ₀ :=
    (g.reversal.mask ch i).trans ⟨And.right,fun y => ⟨e.contained y,y⟩⟩
  have v : Splice.Sound z.width (z.old,D,p₀) := c.bound.sound
  have k := packet (z:=z) v
  have t := qualify e s c.pair h₀ a h ch (D:=D) (p₀:=p₀)
    (by rw [k];exact c.cpt) (by rw [k];exact c.pad) (by rwa [k]) u m
  have sh := Labels.shadow e h₀ a h ch u m
  have y := sparse t sh
  have f := windowed t sh
  rw [show Bands.colors z.width z.board.2.1 = δ from funext e.values.color,k] at sh
  have pl := played e g (g.reversal.mask ch)
  have r := c.strong.full o.tape o.length
  have cp : Bands.Compact z.width z.answer.1.1.1.2.1 z.answer.1.2 :=
    compression (χ:=switched δ (J₀)) (Q:=T₁) (A₀:=E₁) (K:=C) (p:=q) (ρ:=φ)
      (z:=((z.answer.1,z.answer.2.1,z.cut):Shelf F)) (f:=r₁)
      ⟨o.clear.size,o.tape,o.length,o.uniform,o.display.legal,o.display.cross,o.clear,
        fun _ => congrFun o.fees _,o.names,e.virtual,o.fixed,o.labels,o.leaves,o.lasting,
        scope⟩ c.pair (of_played pl) r s
  refine ⟨t,sh,c.strong,c.pair,rated o.tape o.length pl,cp,Pivot.padded z.job ?_,sh.short c.short,
    Needles.prepared (κ:=z.answer.1.2) o.tape s o.length (publish t),y,f⟩
  rw [k]
  exact c.pad

end
end NR15.Root.Pivot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Weave
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m t o i k : ℕ}
  {Q : FamilyOut F (Fin n)} {c : Upper (Fin n)}
  {π p s : Fin n → ℤ} {ρ : Fin n → Fin n} {χ : Fin n → Bool} {r : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {V : Grid F} {K B₁ : Form F (Fin n → F)}
  {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {a₀ b₀ : Slip F (Fin n)} {X Y : List (Slip F (Fin n))} {L : Set (Fin n)}
  {lit : Mem Bool} 

open NR53.Repair.Actual NR53.Postorder NR15.Tier.Track Finset
open NR15.Root.Mid Cut
variable {Z W : List (Fin n)} {δ χ' : Fin n → Bool} {Δ : Set (Fin n)}
  {ν : Replace.Packet F} {size : Cut.Size}


open NR15.Root.Slice NR53.Wedge.Recover
variable {N H a b : ℕ} {j l : Fin n} {φ : Fin n → Fin n}
  {U : Spin.Structure (Fin n)} {w : ℤ}

/-- Intrinsic size of a positive slot.  The correction by the centre's
sign makes this invariant even when the implementing pivot changes colour. -/
def sizeAt (N H : ℕ) (χ : Fin n → Bool) (L : Set (Fin n)) (j : Fin n) : ℤ :=
  N*(dark χ L - signs χ j) + ∑ i : Fin n, if i ∈ L then (↑(H*H):ℤ) else 0

theorem sizeAt_eq :
    sizeAt N H χ L j = (mass (sort N H a) χ L:ℤ) - N*signs χ j := by
  rw [dark_mass]
  unfold sizeAt Slice.sort
  ring

theorem larger (h : N*(a+1) < mass (sort N H (a+1)) χ L) (j : Fin n) :
    (↑(N*a):ℤ) < sizeAt N H χ L j := by
  have y := mul_le_mul_of_nonneg_left (signs_range χ j).2 (show 0 ≤ (N:ℤ) by positivity)
  rw [sizeAt_eq (a:=a+1)]
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem smaller (h : (↑(N*(a+1)):ℤ) < sizeAt N H χ L j) :
    N*a < mass (sort N H a) χ L := by
  have y := mul_le_mul_of_nonneg_left (signs_range χ j).1 (show 0 ≤ (N:ℤ) by positivity)
  rw [sizeAt_eq (a:=a),Nat.mul_add,Nat.mul_one] at h
  rw [mul_neg_one] at y
  omega

def Anchored (N H a : ℕ) (c : Upper (Fin n)) (ρ : Fin n → Fin n) (χ : Fin n → Bool) :=
  ∀ ⦃l U⦄, c.Site l U → ∀ i ∈ U.zone, (↑(N*(a+1)):ℤ) < sizeAt N H χ U.zone (ρ i)

theorem lasting_dark (d : c.Lasting ρ (signs χ)) (v : c.Site w U)
    (k : Fin n) (h : k ∈ U.zone) (p : ρ k = k) : ∃ i ∈ U.zone, χ i = true := by
  induction c with
  | real => exact False.elim v
  | cut =>
    obtain ⟨_,rfl⟩ := v
    obtain ⟨i,a,z⟩ := d k h
    rw [p,edge_self] at z
    exact ⟨i,a,by simpa [signs] using z⟩
  | merge _ _ i j =>
    exact v.elim (fun q => i d.1 q) (fun q => j d.2 q)
  | rise _ _ i => exact i d v

theorem Anchored.deep (g : Anchored N H a c ρ χ) (d : c.Lasting ρ (signs χ))
    (u : Upper.Kept κ.Known r 0 c ρ π p (signs χ) Q A₀) :
    Deep (big (sort N H a) χ) c := by
  intro l U v
  have x : ∃ j ∈ U.zone, ρ j = j := by
    clear g d
    generalize e : (0:ℕ) = o at u
    clear e
    generalize e : signs χ = σ at u
    clear e
    induction u with
    | real => exact False.elim v
    | cut _ h f =>
      obtain ⟨_,rfl⟩ := v
      exact ⟨_,h,f _ h⟩
    | merge _ _ _ i j => exact v.elim i j
    | raise _ _ _ _ _ _ _ _ _ _ _ i => exact i v
    | adjust _ _ f i =>
      obtain ⟨j,h,g⟩ := i v
      exact ⟨j,h,(f _ (v.zone h)).2.2.2.symm.trans g⟩
  obtain ⟨j,h,p⟩ := x
  exact ⟨smaller (g v j h),lasting_dark d v j h p⟩

theorem swap_size (h : j ∈ L) (g : l ∈ L)
    (k : ∀ i ∈ L, i ∈ Z ↔ j ≠ l ∧ (i = j ∨ i = l))
    (out : ∀ i ∈ W, i ∉ L) :
    sizeAt N H (switched χ (Z++W)) L l = sizeAt N H χ L j := by
  have z (i : Fin n) (u : i ∈ L) : i ∈ Z++W ↔ j ≠ l ∧ (i = j ∨ i = l) :=
    List.mem_append.trans ((or_iff_left (fun v => out i v u)).trans (k i u))
  unfold sizeAt
  by_cases e : j = l
  · subst l
    have f (i : Fin n) (u : i ∈ L) : switched χ (Z++W) i = χ i := by
      simp [switched,z i u]
    rw [show dark (switched χ (Z++W)) L = dark χ L by
          refine sum_congr rfl (fun i _ => ?_)
          by_cases t : i ∈ L
          · rw [f i t]
          simp [t],
        show signs (switched χ (Z++W)) j = signs χ j by simp [signs,f j h]]
  let Δ := ({j,l} : Set (Fin n))
  have m : Exactly Δ L [j,l] := by
    intro i
    simp only [Δ,Set.mem_insert_iff,Set.mem_singleton_iff,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun y => ⟨by rcases y with rfl|rfl <;> assumption,y⟩,And.right⟩
  have d (i : Fin n) (u : i ∈ L) :
      signs (switched χ (Z++W)) i = onSide Δ (signs χ) i := by
    simp only [switched,z i u,e,ne_eq,not_false_eq_true,true_and,Δ,signs,onSide,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    cases χ i <;> split <;> simp_all only [Bool.not_true,Bool.not_false,ite_true] <;> grind
  rw [dark_change (by simp [e]) m d,d l g]
  have k : l ∈ Δ := by simp [Δ]
  simp [onSide,k,weight]
  ring_nf
  simp

theorem Anchored.flip (g : Anchored N H a c ρ χ)
    (v : c.Changed ρ φ Z) (out : ∀ i ∈ W, i ∉ c.zone) :
    Anchored N H a c φ (switched χ (Z++W)) := by
  intro l U d i t
  obtain ⟨j,h,k,y,s⟩ := d.changed v
  rw [(s i t).2.1,swap_size h y (fun i e => (s i e).2.2) (fun i e f => out _ e (d.zone f))]
  simpa only [(s i t).1] using g d i t

variable [NeZero n]

def marked (N H b : ℕ) (χ : Fin n → Bool) (μ : Replace.Packet F) (k : ℕ) :=
  (↑(N*b):ℤ) < sizeAt N H χ (Old.area n μ k) (Old.pin n μ k)

theorem Match.exact (s : Match χ μ o δ ν k) :
    marked N H b χ μ o ↔ marked N H b δ ν k := by
  unfold marked sizeAt
  rw [show dark χ (Old.area n μ o) - signs χ (Old.pin n μ o) =
    dark δ (Old.area n ν k) - signs δ (Old.pin n ν k) from s.grade,s.area]

theorem Shadow.depth (s : Shadow χ μ δ ν)
    (h : Depth n μ (marked N H b χ μ) t) : Depth n ν (marked N H b δ ν) t := by
  intro i
  apply le_trans _ (h i)
  apply card_le_card
  intro k v
  obtain ⟨m,g,l⟩ := mem_filter.mp v
  rw [← s.1] at m
  have r := s.2 k (mem_range.mp m)
  exact mem_filter.mpr ⟨m,r.exact.mpr g,r.area.symm ▸ l⟩

theorem unmarked_depth (s : Depth n μ (marked N H b (Bands.colors n lit) μ) t) :
    Depth n μ (heavy n μ lit (sort N H (b+1))) t :=
  s.mono fun _ _ h => larger h.1 _

theorem unmarked_relaxed {D : Postorder.Split.Table}
    (s : Relaxed n μ (Bands.colors n lit) D (marked N H b (Bands.colors n lit) μ) t) :
    Relaxed n μ (Bands.colors n lit) D (heavy n μ lit (sort N H (b+1))) t :=
  s.imp unmarked_depth id

theorem Shadow.relaxed {D D₁ : Postorder.Split.Table}
    (s : Shadow χ μ δ ν)
    (h : Relaxed n μ χ D (marked N H b χ μ) t)
    (low : Fintype.card {i // δ i = true} ≤ Fintype.card {i // χ i = true})
    (steps : D₁.1+1 ≤ 100*Fintype.card {i // χ i = true}+10) :
    Relaxed n ν δ D₁ (marked N H b δ ν) t :=
  h.map s.depth low (Or.inr steps)

end NR15.Root.Weave
