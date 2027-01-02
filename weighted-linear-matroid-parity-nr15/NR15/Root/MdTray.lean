import NR15.Root.MdOutcomes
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

open NR15.Flag
variable {b : ℕ} {lit : Mem Bool} {f : Fin n → Fin n}
  {P' : FamilyOut F (Fin n)} {G' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

structure Space (n N H a b M : ℕ) : Prop where
  room : 2*(n+H*H) ≤ N
  span : a ≤ b+1
  scale : 4*(b+1-a)+24 ≤ M*M
  hinge : 4*a+14 ≤ H
  depth : 4*(b+1)+5+M*M ≤ H

/-- Logical storage at a fixed depth. The threshold a used for physical
storage can be slightly below the depth threshold b. -/
structure Tray (n N H a b M : ℕ) [NeZero n] (d : Upper (Fin n))
    (ρ : Fin n → Fin n) (π₀ : Fin n → ℤ) (δ : Fin n → Bool)
    (μ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) (lit : Mem Bool) : Prop
    extends Stored n d π₀ δ μ D p₀ lit where
  room : Space n N H a b M
  tint : Bands.colors n lit = δ
  leaves : Weave.Anchored N H a d ρ δ
  tally : Relaxed n μ δ D (Weave.marked N H b δ μ) (M*M)
  count : μ.1 ≤ N
  rows : 100*Fintype.card {i // δ i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // δ i = true}

theorem rows (g : Mem Bool) (n : ℕ) :
    NR15.Compact.Size g n = Fintype.card {i : Fin n // Bands.colors n g i = true} := by
  have v := Fintype.card_congr (Flip.ident (P:=fun i => Bands.colors n g i = true)
    (enumerate_spec g n) (fun _ => Iff.rfl))
  rw [Fintype.card_fin] at v
  have r : (enumerate g n).1 = NR15.Compact.Size g n := (NR15.Compact.built g n).size
  exact r.symm.trans v

namespace Space
variable (e : Space n N H a b M₀)
include e

theorem active : 0 < M₀ := Nat.pos_of_ne_zero (fun z => by
  have h := e.scale
  rw [z,Nat.mul_zero] at h
  omega)

theorem small : M₀ ≤ H := by
  have := e.depth
  have := Nat.le_mul_of_pos_right M₀ e.active
  omega

theorem width : b+1 ≤ H := by have := e.depth;omega
theorem big : 2 ≤ H := by have := e.hinge;omega
theorem cols : n + H*H ≤ N := by have := e.room;omega
end Space

namespace Tray
variable (w₂ : Tray n N H a b M₀ γ f π χ μ D p₀ lit)
include w₂

theorem primary :
    Relaxed n μ (Bands.colors n lit) D (heavy n μ lit (sort N H (b+1))) (M₀*M₀) :=
  unmarked_relaxed (by rw [w₂.tint];exact w₂.tally)

theorem permit : Shell.Permit n N H a (b+1) M₀ μ D p₀ lit := by
  have h := w₂.room
  refine ⟨⟨?_,h.room,?_,w₂.count,h.big,h.active,h.small,h.width,w₂.primary⟩,?_,h.span,h.scale⟩
  · change Raw n (Bands.colors n lit) μ D p₀
    rw [w₂.tint]
    exact w₂.bound.toRaw
  · rw [Pivot.rows,w₂.tint]
    have := w₂.run
    omega
  rw [w₂.tint]
  exact w₂.window

theorem maid (k : Upper.Kept (orderTag n μ).Known true 0 γ f π p (signs χ) P' G')
    (l : μ.1 = γ.nodes) (g : γ.Lasting f (signs χ)) :
    Maid n N H a M₀ μ D p₀ lit := by
  have v := w₂.permit.toLayout
  refine ⟨{ v with bottom := le_rfl, depth := v.depth.mono (fun k _ => v.both k) },
    ?_,w₂.room.hinge,?_⟩
  · rw [w₂.tint]
    exact w₂.close
  rw [w₂.tint]
  exact ⟨γ,f,π,p,P',G',k,l,w₂.strong.ripe,w₂.leaves.deep g k⟩

theorem logarithm : logFactor (D.1+1) ≤ 8*logFactor N := by
  have e := w₂.run
  have j := w₂.room.cols
  exact (logFactor_mono (by omega : D.1+1 ≤ N)).trans (by omega)

end Tray

theorem next_resolution
    (c : Tray z.width N H a b M₀ d ρ π₀ δ z.old D p₀ z.board.2.1)
    (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (o : Wave.Next z d r₁ φ (twist (J₀) π₀) q (switched δ (J₀)) T₁ E₁ C B)
    (g : Upper.Reversal d ρ φ π₀ τ (signs δ) E M w b₀ t₀ Z₀ W q T₁ E₁ C B)
    (s : Wave.Eligible z (supplyAt z D p₀) (D.1+1) Z₀)
    (v : Weave.Shadow δ z.old (switched δ (J₀)) z.answer.1.2)
    (x : Stored z.width d (twist (J₀) π₀) (switched δ (J₀)) z.answer.1.2
      z.notes z.mapAt z.answer.1.1.1.2.1)
    (low : Fintype.card {i // switched δ (J₀) i = true} ≤ Fintype.card {i // δ i = true})
    (height : z.height ≤ 3 * Fintype.card {i // δ i = true}) :
    Tray z.width N H a b M₀ d φ (twist (J₀) π₀) (switched δ (J₀)) z.answer.1.2
      z.notes z.mapAt z.answer.1.1.1.2.1 := by
  have h := c.rows
  have p := s.records (j:=2*z.height) le_rfl
  exact ⟨x,c.room,funext o.clear.color,c.leaves.flip g.changes e.outside,v.relaxed c.tally low (by omega),
    v.1.symm.trans_le c.count,by omega,by omega⟩

def widthBound (b M : ℕ) := 4*(b+1)+5+M*M

theorem operational
    (c : Tray z.width N H a b M₀ d ρ π₀ δ z.old D p₀ z.board.2.1)
    (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (s : Wave.Eligible z (supplyAt z D p₀) (D.1+1) Z₀)
    (y : Exactly Δ₀ d.zone Z₀) (u : (J₀).Nodup)
    (height : z.height ≤ 3 * Fintype.card {i // δ i = true})
    (ls : Limits H (Z₀.length+2*widthBound b M₀) s₀)
    (lf : Limits H (Z₀.length+W.length) s₀) :
    Conditions z (supplyAt z D p₀) (D.1+1) Z₀ N H s₀ (widthBound b M₀) := by
  have d : Relaxed z.width z.job.1 (Bands.colors z.width z.board.2.1) D
      (heavy z.width z.job.1 z.board.2.1 (sort N H (b+1))) (M₀*M₀) := by
    rw [packet (z:=z) c.bound.sound]
    exact c.primary
  have e₀ := c.rows
  exact shelter s d c.room.cols (by omega) c.count c.logarithm c.room.depth ls
    (by rw [e.pivots y u];exact lf)

end
end NR15.Root.Pivot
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

open NR15.Flag
variable {b : ℕ} {lit : Mem Bool} {f : Fin n → Fin n}
  {P' : FamilyOut F (Fin n)} {G' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

/-- Pay for the long side of the rectangular batch. The work for a
single change decreases when the motion window is wider. -/
def size (H M k : ℕ) := 2*H*M+k/M

theorem arithmetic (r : Space n N H a b M₀) {k l : ℕ}
    (f : k ≤ l+2*widthBound b M₀) (p : 20*l+5 ≤ H*H) :
    Limits H k (size H M₀ l) := by
  have h := r.hinge
  have c := r.active
  have z := r.depth
  have w : 2*widthBound b M₀ ≤ 2*H := Nat.mul_le_mul_left _ z
  have e : H ≤ H*M₀ := Nat.le_mul_of_pos_right _ c
  have t : 14*H ≤ H*H := Nat.mul_le_mul_right H (by omega)
  have i : 2*H*M₀ ≤ size H M₀ l := Nat.le_add_right ..
  rw [mul_assoc] at i
  refine ⟨r.big,by omega,by omega,?_⟩
  have L : M₀ ≤ H := (Nat.le_mul_of_pos_left _ c).trans
    ((Nat.le_add_left (M₀*M₀) _).trans z)
  have u : k ≤ 2*M₀*size H M₀ l := by
    have g := Nat.div_add_mod l M₀
    have y := Nat.mod_lt l c
    have a := e.trans (Nat.le_mul_of_pos_right (H*M₀) c)
    unfold size
    rw [show 2*M₀*(2*H*M₀+l/M₀) = 4*(H*M₀*M₀)+2*(M₀*(l/M₀)) by ring]
    omega
  calc
    H*k ≤ H*(2*M₀*size H M₀ l) := Nat.mul_le_mul_left _ u
    _ = 2*(H*M₀)*size H M₀ l := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ i

theorem same_rows {Y : List (Fin n)} (u : Y.Nodup) (w : weight (signs χ) Y = 0) :
    Fintype.card {i // switched χ Y i = true} = Fintype.card {i // χ i = true} := by
  have m : Exactly {i | i ∈ Y} Set.univ Y := fun i => by simp
  have h (i : Fin n) (_ : i ∈ (Set.univ : Set (Fin n))) :
      signs (switched χ Y) i = onSide {i | i ∈ Y} (signs χ) i := by
    by_cases y : i ∈ Y <;> cases r : χ i <;> simp [signs,switched,y,r,onSide]
  have t := dark_change u m h
  rw [w,sub_zero,rows_eq,rows_eq] at t
  simpa only [Fintype.card_subtype,Bands.rows,Set.mem_univ,true_and,and_true,Nat.cast_inj] using t

theorem resolution
    (c : Tray z.width N H a b M₀ d ρ π₀ δ z.old D p₀ z.board.2.1)
    (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (h₀ : T w b₀ t₀ y₀) (u : w+weight τ W = 0)
    (h : vac (M.C (term F W.reverse * t₀)) ≠ 0) (ch : Chose Δ₀ d.zone E t₀)
    (o : Wave.Next z d r₁ φ (twist (J₀) π₀) q (switched δ (J₀)) T₁ E₁ C B)
    (g : Upper.Installed (z.job.session (Equiv.refl (Fin z.width))) d ρ φ π₀ τ
      (signs δ) E M w b₀ t₀ Z₀ W q T₁ E₁ C B)
    (scope : ∀ i ∉ d.zone, r₁ i = i) :
    Conditions z (supplyAt z D p₀) (D.1+1) Z₀ N H
      (size H M₀ (number z)) (widthBound b M₀) ∧
    Weave.Shadow δ z.old (switched δ (J₀)) z.answer.1.2 ∧
    Tray z.width N H a b M₀ d φ (twist (J₀) π₀) (switched δ (J₀)) z.answer.1.2
      z.notes z.mapAt z.answer.1.1.1.2.1 := by
  obtain ⟨v,x,c₁⟩ := step e h₀ u h ch o g scope c.toStored
  obtain ⟨_,_,_,_,height⟩ := Wave.capacity e h₀ u h ch
  have t := (root_tight (e.tape.clean.build.good.sound.bound h₀).1 e.direct u h).2
  have f := g.reversal
  have l : weight (signs δ) (J₀) = 0 := by
    simpa only [← f.balance,weight,List.map_append,List.sum_append] using t
  have x₁ := next_resolution c e o f v x c₁ (same_rows f.nodup l).le height
  have m : number z = Z₀.length+W.length := e.pivots (f.mask ch) f.nodup
  have a₁ : number z ≤ z.height := le_max_left _ _
  have p : 20*number z+5 ≤ H*H := by have := c.rows;omega
  exact ⟨operational c e v (f.mask ch) f.nodup height
    (arithmetic c.room (by omega) p) (arithmetic c.room (by omega) p),x,x₁⟩

end
end NR15.Root.Pivot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

open NR15.Root.Mid
variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

abbrev Scroller (F : Type) := Shelf F × Postorder.Split.Table × Mem ℕ

def wheel (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) :
    Scroller F := (((((z.width,z.board.2.1,V),z.fee),z.old),z.2),D,p₀)

structure Roll (n N H a b M : ℕ) [NeZero n] (z : Shelf F)
    (V : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) (c : Upper (Fin n))
    (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (s : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  ok : Shelf.Ok z c r ρ π τ s Q A₀ A
  tray : Tray n N H a b M c ρ π s z.old D p₀ z.board.2.1
  lined : Match.Lined (Bands.colors n z.board.2.1)
    (lowTable z.old z.board.2.1 N H a (Spin.physical (forestForm A A₀))) V

def call (x : Scroller F) (N H a M : ℕ) (v ω : Mem Bool) :=
  access (x.1.launch v ω) x.2.1 x.2.2 N H a M

def Ordered (N H a b M Q k : ℕ) (x : Payload F) (y : Receipt F) :=
  ∃ (z : Wave F), ∃ f p V U G, ∃ (Y : List (Fin z.width)),
    x = access (brush z V) f p N H a M ∧ y = receipt z U G ∧
    k = number z ∧ Complete z f p N H a M Q V U G Y (size H M k) (widthBound b M)

theorem receipt_eq (x : Wave F) (U G : Grid F) :
    receipt x U G =
      (wheel ((x.answer.1,x.answer.2.1,x.cut) : Shelf F) G x.notes x.mapAt,
        (boards x U).2.2) := by
  have h := row_bits x U
  exact congrArg (fun a : ℕ × Mem Bool =>
    (wheel (((((a.1,a.2,G),x.raised),x.job.refreshed),x.answer.2.1,x.cut) : Shelf F)
      G x.notes x.mapAt,(boards x U).2.2)) (Prod.ext h.2 h.1 :
    ((brush x U).current.2.1,(brush x U).current.2.2.1) =
    (x.current.2.1,x.current.2.2.1))

set_option maxHeartbeats 2200000 in
theorem Roll.act (u₀ : Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A)
    (picks : ∀ i : Fin n, v i.val = true ↔ i ∈ Δ)
    (singles : ∀ i : Fin n, ω i.val = true ↔ i ∈ W)
    (unique : W.Nodup) (outside : ∀ i ∈ W, i ∉ c.zone) (contained : Δ ⊆ c.zone)
    (h₀ : Q w b u y) (s₁ : w+weight τ W = 0)
    (h : vac (A.C (term F W.reverse * u)) ≠ 0) (ch : Chose Δ c.zone A₀ u)
    (cost : Limited (orderTag n z.old) π Δ e₀) :
    ∃ r' φ Z q Q' A₁ C B G t,
      Upper.Reversal c ρ φ π τ (signs s) A₀ A w b u Z W q Q' A₁ C B ∧
      Roll n N H a b₀ M₀ (z.after v ω) G (z.launch v ω).notes (z.launch v ω).mapAt
        c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C ∧
      (∀ i, r (r' i) = r i) ∧ (∀ i ∉ c.hidden, r' i = r i) ∧
      Weave.Shadow s z.old (switched s (Z++W)) (z.after v ω).old ∧
      (∀ i ∉ c.zone, q i = twist W τ i) ∧
      Regraded (orderTag n z.old) (orderTag n (z.after v ω).old) 1 π Δ ∧
      Flip.Encodes t (Spin.physical B) (switched s (Z++W)) ∧
      Ordered N H a b₀ M₀ e₀ (Z.length+W.length)
        (call (wheel z V D p₀) N H a M₀ v ω)
        (wheel (z.after v ω) G (z.launch v ω).notes (z.launch v ω).mapAt,t) := by
  have w₀ := u₀.ok.width
  subst n
  have a₀ := u₀.ok
  have c₀ := u₀.tray
  have e := a₀.wave picks singles unique outside contained
  obtain ⟨r',φ,Z,q,Q',A₁,C,B,g,l,f,o⟩ := e.act h₀ s₁ h ch
  let x := z.launch v ω
  have scope (i : Fin z.width) (t : i ∉ c.zone) : r' i = i :=
    (o _ (fun h => t (c.hidden_subset h))).trans (a₀.scope i t)
  have b : Shelf.Ok (z.after v ω) c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C :=
    ⟨l.clear.size,l.tape,l.length,l.uniform,l.display.legal,l.display.cross,l.clear,
      fun _ => congrFun l.fees _,l.names,e.virtual,l.fixed,l.labels,l.leaves,l.lasting,scope⟩
  have m := g.reversal.mask ch
  obtain ⟨y,d,c₁⟩ := resolution c₀ e h₀ s₁ h ch l g scope
  have r₀ := c₀.maid a₀.tape a₀.length a₀.lasting
  have r₁ := c₁.maid b.tape b.length b.lasting
  have dep : Deep (big (sort N H a) (Bands.colors z.width z.board.2.1)) c := by
    rw [c₀.tint]
    exact c₀.leaves.deep a₀.lasting a₀.tape
  have val := validate e m g.reversal l c₀.rated
    c₁.rated r₀ r₁ dep c₀.strong.ripe cost
    (Nat.mul_le_mul_right _ c₀.room.hinge) y u₀.lined
  let U := Pivot.first x D p₀ N H a V
  let G := Pivot.last x N H a U
  have k : Z.length+W.length = number x := (e.pivots m g.reversal.nodup).symm
  refine ⟨r',φ,Z,q,Q',A₁,C,B,G,(boards x U).2.2,g.reversal,⟨b,c₁,val.2.1⟩,
    f,o,d,g.outside,repriced e.attached.readable,val.2.2,x,D,p₀,V,U,G,Z,rfl,
    (receipt_eq x U G).symm,k,?_⟩
  rw [k]
  exact val.1

end NR15.Root.Pivot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR15.Root.Tidy NR15.Spur

/-- Itemised budget. Only Q and k are charged per touched coordinate;
M is the square-root depth bound for the current phase. -/
def price (δ : ℝ) (N H a M Q k : ℕ) : ℝ :=
  max (max (Tidy.bill δ N H M Q)
    (Thin.Ready.Price δ N H a M k))
    (max ((N:ℝ)+(H*H:ℕ)*Slice.rate N) (Press.bill δ H (size H M k) N))

theorem ceiling {V₁ V₂ : Grid F} {x : Wave F} {Z : List (Fin x.width)} {k : ℕ}
    (u : Complete x D p₀ N H a M₀ Q₀ V V₁ V₂ Z (size H M₀ k) l)
    (f : k = number x) :
    Funded δ₀ x D p₀ N H a M₀ Q₀ (size H M₀ k) (price δ₀ N H a M₀ Q₀ k) := by
  refine ⟨⟨le_max_of_le_left (le_max_left _ _),
    by rw [← f];exact le_max_of_le_left (le_max_right _ _),?_⟩,
    le_max_of_le_right (le_max_right _ _)⟩
  obtain ⟨_,z,_⟩ := u.opening.ready
  apply le_max_of_le_right
  apply le_max_of_le_left
  change (x.old.1:ℝ)+((D.1:ℝ)+1)*(((x.width:ℝ)+1)*logFactor x.old.1) ≤ _
  have r := z.few
  have p : D.1+1 ≤ H*H := by omega
  have m : (D.1:ℝ)+1 ≤ (↑(H*H):ℝ) := by exact_mod_cast p
  exact add_le_add (Nat.cast_le.mpr z.slots)
    (mul_le_mul m (mul_le_mul (add_le_add_left (Nat.cast_le.mpr z.cols) 1)
      (Nat.cast_le.mpr (logFactor_mono z.slots)) (by positivity) (zero_le_one.trans (one_base _)))
      (by positivity) (by positivity))

theorem ordered {Xs : ι → Payload F} {Ys : ι → Receipt F}
    {N H a b M Q k : ι → ℕ} (d₀ : 0 < δ₀)
    (v₀ : ∀ i, Ordered (N i) (H i) (a i) (b i) (M i) (Q i) (k i) (Xs i) (Ys i)) :
    Paid F Xs Ys (fun i => price δ₀ (N i) (H i) (a i) (M i) (Q i) (k i)) := by
  unfold Ordered at v₀
  choose x D p V U G Z t using v₀
  have a₀ : Xs = fun i => access (brush (x i) (V i)) (D i) (p i) (N i) (H i)
      (a i) (M i) := funext fun i => (t i).1
  rw [a₀]
  exact (paid_all d₀ (fun i => (t i).2.2.2)
    (fun i => ceiling (t i).2.2.2 (t i).2.2.1)).congr fun i => (t i).2.1.symm

end NR15.Root.Pivot
