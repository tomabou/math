import NR15.Root.HiProvenance
import NR15.Root.HiPassport
import NR15.Root.HiAligned

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n r p h : ℕ} {A : Mat F r p}
  {J : Selection p} {S : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {C : Matrix (Fin n) (Fin n) F} {i : Fin n}
  {z y : Depot F} {x : Tableau F} {v : Addr} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F} {live : Mem Bool} {b : Mem ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {M : Fin n → Fin n}
  {g : ↥S → Fin n} {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}
open NR53.Phys.Bands

variable [NeZero n] {e : ℕ} {A₁ : Mat F r p} {w₁ : Fin p → ℤ}
  {K : Selection p} {T : Selection r} {L₁ : Prices r e}
  {l₁ u : Ordinary.Answer}
  {z₀ z₁ : Depot F} {x₀ x₁ : Tableau F} {v₀ v₁ : Addr}
  {d₁ d₂ : Packing.IndexStack F}
open NR53.Wedge.Spin.Fold

open NR53.Branched.Restart NR15.Flag.Aux NR53.Repair.Actual
variable {mp : Courier.Mix F}
structure Relay (n p : ℕ) (z₀ z₁ : Depot F) (x₀ x₁ : Tableau F)
    (v₀ v₁ : Addr) (m : Courier.Mix F) (G : Matrix (Fin n) (Fin n) F) : Prop where
  size : z₁.1.1.1.1.1 = n
  rows : z₁.1.1.1.1.2 = z₀.1.1.1.1.2
  number : ∀ i < p, ∀ b, armID v₀ i b = armID v₁ i b
  status : Courier.Status G z₁.1.1.1.2.2.2 (realID n p v₀) z₀.1.1.1.1.2 m
  raw : readable n x₁ = cut z₁.1.1.1.2.2.2 (Repair.transport G (readable n x₀))
  map : ∀ i : Fin n, survives (Branched.start z₀ 0) (log n) i → G i = axis F i
  retained : ∀ Z : Set (Fin n), (∀ i, i ∉ Z) →
    Retained (Branched.start z₀ 0) (Branched.start z₁ 0) (log n) id Z

theorem depth_pos {x y : Cabinet F} {f g : Replace.Packet F}
    (a : Catalog n x f) (b : Catalog n y g) (q : Shadow n f g 3)
    (h : 4 < Level.depth x i.val) : 0 < Level.depth y i.val := by
  obtain ⟨k,u,m,v⟩ := a.row i (show 4 < Level.depth x i.val from h)
  obtain ⟨l,t⟩ := q.saved _ (deepen a.marked u m ((by decide : 3 < 4).trans_eq v.symm))
  exact (Nat.zero_le _).trans_lt (b.bound t.right (t.mem.mp m))

local notation "o₁" => office r p z v l u x

set_option maxHeartbeats 1600000 in
theorem relay (a₀ : Passport n r p z₀ x₀ v)
    (a : Branched.Full A w L J S l (z,x,v) d₀)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
    (valid : Cedar.Legal n (initialArchive z₀)) (j₀ : x.1 = x₀.1)
    (a₁ : Passport n r p (convert o₁).1 (convert o₁).2.1 (convert o₁).2.2)
    (t : Ride n z₀ z) (b : Save n z₀ z x) :
    ∃ G, Relay n p z₀ (convert o₁).1 x₀ (convert o₁).2.1 v (convert o₁).2.2
      (bitsAt n (initialArchive z) x) G := by
  obtain ⟨τ,B,s,α,d⟩ := source a c₀ e₀ t.size
  obtain ⟨G,E,m⟩ := receive a c₀ e₀ t.size
  obtain ⟨T,y,y',m₀,m₁,p₀,rfl⟩ := m.labels
  obtain ⟨r₁,o⟩ := a₀.archive
  obtain ⟨r₂,j⟩ := a₁.archive
  have y₀ := d.catalog a c₀ e₀
  have t₀ := (d.keep a c₀ e₀ b.guide valid b.age).shadow
  have q (i : Fin n) (e : 3 < (z₀.2 i.val).2.1) : ∀ k < (initialArchive z).1,
      i ∈ Old.area n (initialArchive z) k → ¬ Tiny (Old.area n (initialArchive z) k) :=
    fun _ g => b.guide.shadow.no_tiny b.guide.thick (by rw [b.book.height];exact e) g
  have w (i : Fin n) (e : 3 < (z₀.2 i.val).2.1) := m.still i (q i e)
  have old : readable n x = readable n x₀ := by
    ext i j
    exact congrArg (fun z => Flip.cell z i.val j.val) j₀
  have r' := m.raw
  rw [old] at r'
  have f : Folio (Branched.start z₀ 0) (Branched.start (convert o₁).1 0)
      (initialArchive z₀) (Prod.fst o₁).tape r₁ r₂ (readable n x₀) (readable n (convert o₁).2.1) := by
    refine ⟨b.book,y₀,t₀,o,j,fun i => ⟨a₀.sums i,a₁.sums i⟩,
      fun i => ⟨a₀.depth i,a₁.depth i⟩,?_,?_,(d.dimensions.2.trans t.rows).symm⟩
    · intro i e
      have l₀ := a₀.real T y m₀ i ((by decide : 3 < 4).trans e)
      refine ⟨?_,?_⟩
      · have l := depth_pos b.book y₀ t₀ e
        obtain ⟨⟨k,b'⟩,rfl⟩ := l₀
        have q' := a₁.label T y' m₁ k b'
        rw [p₀] at q'
        exact (a₀.label T y m₀ k b' ((by decide : 0 < 4).trans e)).trans (q' l).symm
      rw [← a₁.prices]
      exact ((t.price i ((by decide : 2 < 4).trans e)).symm.trans (quote a t.size i).symm).trans
        (initial_price d c₀ e₀ (m.clear i l₀) (q i ((by decide : 3 < 4).trans e))).symm
    intro i k e e'
    change _ = readable n (Prod.fst o₁).table i k
    rw [r']
    exact (identity_entry (w i e) (w k e') (m.clear i (a₀.real T y m₀ i e))
      (m.clear k (a₀.real T y m₀ k e'))).symm
  refine ⟨G,a₁.size,d.dimensions.2.trans t.rows,?_,?_,r',fun i h => w i (kept o.sound h),
    fun _ e => f.retained e⟩
  · intro i h b
    exact (signal_id m₀ ⟨i,h⟩ b).trans
      ((congrArg (fun y => (y (⟨i,h⟩,b) : Fin n).val) p₀.symm).trans (signal_id m₁ ⟨i,h⟩ b).symm)
  rw [real_id m₀,← t.rows]
  exact m.status

end Logbook
end NR15.Root.High
