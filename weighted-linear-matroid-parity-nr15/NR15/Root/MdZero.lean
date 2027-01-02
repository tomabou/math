import NR15.Root.MdTray
import NR15.Root.MdCover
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

open NR15.Filtered NR53.Repair.Actual.Forest NR53.Skew Matrix
open NR15.Compact
variable {R : Set (Fin n)} {keep : Mem Bool} {μ : Replace.Packet F} {lit : Mem Bool}

omit [NeZero n] in
theorem projective {E K K₁ : Matrix (Fin n) (Fin n) F} (e : Forest.Block R E)
    (g : ∀ i j, K₁ i j = if i ∈ R ∧ j ∈ R then K i j else 0) (i j : Fin n) :
    Repair.transport E K₁ i j =
      if i ∈ R ∧ j ∈ R then Repair.transport E K i j else 0 := by
  have u (x y : Fin n) (h : E x y ≠ 0) : x ∈ R ↔ y ∈ R := by
    by_cases r : x = y
    · rw [r]
    have a : (E-1) x y ≠ 0 := by simpa [Matrix.one_apply,r] using h
    exact iff_of_true (e _ _ a).1 (e _ _ a).2
  have r (u : Fin n → F) : (if i ∈ R ∧ j ∈ R then ∑ k, u k else 0) =
      ∑ k, if i ∈ R ∧ j ∈ R then u k else 0 := by
    by_cases t : i ∈ R ∧ j ∈ R <;> simp [t]
  simp only [Repair.transport,Matrix.mul_apply,Matrix.transpose_apply]
  rw [r]
  apply sum_congr rfl
  intro l hl
  simp only [Finset.sum_mul]
  rw [r]
  apply sum_congr rfl
  intro k hk
  by_cases v : E i k = 0
  · simp [v]
  by_cases w : E j l = 0
  · simp [w]
  rw [g,← u _ _ v,← u _ _ w]
  split <;> simp

abbrev Strip (F : Type) := (ℕ × Grid F × Mem Bool) × NR15.Compact.Directory
def rect (x : Strip F) : Grid F :=
  rectangle (count x.2) x.1.1 fun i j =>
    if x.1.2.2 (row x.2 i) ∧ x.1.2.2 j then x.1.2.1 (row x.2 i) j else 0

def fill (x : Strip F) : Grid F :=
  tab (fun _ => 0) x.1.1 fun i => rect x (whereIs x.2 i)

def gone (n : ℕ) (V : Grid F) (lit keep : Mem Bool) : Grid F :=
  fill ((n,V,keep),NR15.Compact.build lit n)

omit [NeZero n] in
theorem gone_value (i j : Fin n) (h : lit i.val = true)
    (v : ∀ i : Fin n, keep i.val = true ↔ i ∈ R) :
    gone n V lit keep i.val j.val =
      if i ∈ R ∧ j ∈ R then V i.val j.val else 0 := by
  let q := NR15.Compact.build lit n
  have y := (built lit n).right i.val i.isLt h
  rw [gone,fill,tab_in _ _ i.isLt,rect,rectangle_in _ y.1 j.isLt]
  change (if keep (row q (whereIs q i.val)) ∧ keep j.val then V (row q (whereIs q i.val)) j.val
    else 0) = _
  rw [show row q (whereIs q i.val) = i.val from y.2]
  simp only [v]

def fixedFee (n : ℕ) (keep : Mem Bool) (p : Mem ℤ) := tab 0 n fun i => if keep i then p i else 0

def wash (x : Shelf F) (keep : Mem Bool) : Shelf F :=
  (((((x.width,x.board.2.1,gone x.width x.board.2.2 x.board.2.1 keep),
    fixedFee x.width keep x.fee)),x.old),x.2)

theorem chromatic
    (ok : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (inside : c.zone ⊆ R) (v : ∀ i : Fin n, keep i.val = true ↔ i ∈ R) :
    Shelf.Ok (wash z keep) c r ρ (zeroAt R π) (zeroAt R τ) s Q A₀ (shut R A) := by
  have b := ok.tape.clean.build
  have m : ∀ i ∈ c.zone, π i = zeroAt R π i ∧ τ i = zeroAt R τ i ∧
      signs s i = signs s i ∧ ρ i = ρ i :=
    fun i h => ⟨(zeroAt_in (inside h)).symm,(zeroAt_in (inside h)).symm,rfl,rfl⟩
  have y : Flip.Encodes (wash z keep).board
      (Spin.physical (forestForm (shut R A) A₀)) s := by
    refine ⟨ok.width,ok.values.color,?_,(forestForm _ _).table_alt _,?_⟩
    · intro i j t
      change gone z.width z.board.2.2 z.board.2.1 keep i.val j.val = _
      rw [ok.width,gone_value i j ((ok.values.color i).trans t) v,ok.values.row i j t,
        shut_square b inside]
    intro i j h
    rw [shut_square b inside] at h
    split at h
    · exact ok.values.graded i j h
    exact (h rfl).elim
  refine ⟨ok.width,.adjust ok.tape (sign_odd _) m,ok.length,ok.uniform,shut_legal ok.direct,
    shut_blank ok.openAt,y,?_,ok.names,ok.virtual,ok.fixed,ok.labels,
    ok.leaves.congr (fun i h => ⟨(m i h).1,rfl⟩),ok.lasting,ok.scope⟩
  intro i
  change fixedFee z.width keep z.fee i.val = _
  rw [ok.width,fixedFee,tab_in _ _ i.isLt]
  simp only [v,ok.fees,zeroAt]

theorem Roll.shut (d : Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A)
    (inside : c.zone ⊆ R) (v : ∀ i : Fin n, keep i.val = true ↔ i ∈ R) :
    Roll n N H a b₀ M₀ (wash z keep) (gone z.width V z.board.2.1 keep) D p₀ c r ρ
      (zeroAt R π) (zeroAt R τ) s Q A₀ (Nested.shut R A) := by
  refine ⟨chromatic d.ok inside v,?_,?_⟩

  · have q : Weave.Rated n (wash z keep).old c.zone (zeroAt R π) :=
      fun x w y => d.tray.rated x w (fun i h => (y i h).trans (zeroAt_in (inside h)))
    exact {d.tray with toStored := {d.tray.toStored with rated := q}}
  have u (t : ℕ) (h : t < z.old.1) : Old.area n z.old t ⊆ R := by
    intro i f
    exact inside (d.ok.tape.taped.span.inside t (Nat.zero_le _)
      (by rwa [Nat.zero_add,← d.ok.length]) i f)
  have y := (Thin.supported (pick:=fun k =>
    ¬heavy n z.old z.board.2.1 (Slice.sort N H a) k) d.tray.bound.toRaw
    (fun t h _ => u t h) le_rfl).2
  have x := projective y (shut_square (M:=A) d.ok.tape.clean.build inside)
  intro i j h
  change gone z.width V z.board.2.1 keep i.val j.val =
    lowTable z.old z.board.2.1 N H a _ i j
  rw [d.ok.width,gone_value i j (lit:=z.board.2.1) h v,d.lined i j h]
  exact (x i j).symm

theorem wheel_wash (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (keep : Mem Bool) :
    wheel (wash z keep) (gone z.width V z.board.2.1 keep) D p₀ =
      (wash (wheel z V D p₀).1 keep,D,p₀) := rfl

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

open NR15.Filtered NR53.Repair.Actual.Forest NR53.Skew Matrix
open NR15.Compact
variable {R : Set (Fin n)} {keep : Mem Bool} {μ : Replace.Packet F} {lit : Mem Bool}

theorem pay_fill (a : ι → Strip F) (b : Budget T)
    (s : ∀ i, Match.Room (a i).1.1 (count (a i).2) (T i)) :
    Paid F a (fun i => fill (a i)) T := by
  have u : Fixed F (fun x : Strip F => count x.2) := by circuit
  have q : Fixed F (fun x : (Strip F × ℕ) × ℕ =>
    if x.1.1.1.2.2 (row x.1.1.2 x.1.2) ∧ x.1.1.1.2.2 x.2 then
      x.1.1.1.2.1 (row x.1.1.2 x.1.2) x.2 else 0) := by
    simp_rw [ite_and]
    circuit
  have y := u.payRect Fixed.left.fst q a b (fun i => ⟨(s i).2.1,(s i).1,(s i).2.2⟩)
  have v : Fixed F (fun x : (Strip F × Grid F) × ℕ =>
    x.1.2 (whereIs x.1.1.2 x.2)) := by circuit
  have z : Fixed F (fun _ : Strip F × Grid F => (fun _ : ℕ => (0:F))) := by circuit
  exact (Paid.input.pair y).seq
    (Fixed.left.fst.fst.payTab z v _ b (fun i => (s i).1))

theorem pay_wash (a : ι → Shelf F × Mem Bool) (b : Budget T)
    (s : ∀ i, Match.Room (a i).1.width (NR15.Compact.Size (a i).1.board.2.1 (a i).1.width) (T i)) :
    Paid F a (fun i => wash (a i).1 (a i).2) T := by
  have g := Paid.input (F:=F) (a:=a) (T:=T)
  have n := g.fst.fst.fst.fst.fst
  have h (i) := (s i).1
  have st := g.fst.fst.fst.fst.snd
  have d := (st.fst.pair n).seq (pay_build _ b h)
  have m := ((n.pair (st.snd.pair g.snd)).pair d).seq
    (pay_fill _ b (fun i => by
      have e := s i
      erw [← (built (a i).1.board.2.1 (a i).1.width).size] at e
      exact e))
  have q : Fixed F (fun x : (Shelf F × Mem Bool) × ℕ =>
      if x.1.2 x.2 then x.1.1.fee x.2 else 0) := by circuit
  have f := Fixed.left.fst.fst.fst.fst.payTab (.int 0) q a b h
  exact (((n.pair (st.fst.pair m)).pair f).pair g.fst.fst.snd).pair g.fst.snd

variable {N₀ H₀ : ι → ℕ} {zs : ι → Shelf F}

theorem pay_discard
    (u₀ : ∀ i, (zs i).width + H₀ i * H₀ i ≤ N₀ i)
    (u₁ : ∀ i, NR15.Compact.Size (zs i).board.2.1 (zs i).width ≤ H₀ i*H₀ i)
    (v : ι → Mem Bool) :
    Paid F (fun i => (zs i,v i)) (fun i => wash (zs i) (v i))
      (fun i => ((N₀ i:ℝ)+1)*((H₀ i:ℝ)*(H₀ i:ℝ)+1)) := by
  apply pay_wash
  · exact fun _ => one_le_mul_of_one_le_of_one_le (by simp) (by exact le_add_of_nonneg_left (by positivity))
  intro i
  have a : (↑((zs i).width):ℝ) ≤ (N₀ i:ℝ)+1 := by
    exact_mod_cast (show (zs i).width ≤ N₀ i+1 by have := u₀ i;omega)
  have b : (↑(NR15.Compact.Size (zs i).board.2.1 (zs i).width):ℝ) ≤
      (H₀ i:ℝ)*(H₀ i:ℝ)+1 := by exact_mod_cast (u₁ i).trans (Nat.le_succ _)
  exact ⟨a.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))),
    b.trans (le_mul_of_one_le_left (by positivity) (by simp)),by
      rw [mul_comm]
      exact mul_le_mul a b (by positivity) (by positivity)⟩

end NR15.Root.Pivot
