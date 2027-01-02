import NR15.Tier.SrGround

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect

theorem Started.source
    (b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z)
    (h : Joined pivot price delay times color arm K) (o : Bands.Ordered n z) :
    Observed.Source n a (conclude z) := by
  obtain ⟨_,_,_,_,_,_,_,_,r,q,l,v⟩ := b.ready
  have w := Front.walk r.ready
  obtain ⟨_,_,e⟩ := Actual.arrive r h w q l v
  obtain ⟨_,_,_,_,_,_,_,j,_,f⟩ := e.reached
  have y := Observed.source j f b.depth (o.walk w) b.sum
  have m : rows (conclude z) = a := (congrArg Prod.snd w.finished.2.2).trans b.row
  rw [← m]
  exact y

def cap (n a : ℕ) (z : Cabinet F) : Mem (Pile F) :=
  tab (blankPile F) n fun i => canon (Archive.empty F n a) (z.2 i)

def heads (n : ℕ) (z : Cabinet F) := tab 0 n (pins z)

theorem replay_piles {xs : List (Fold.Slip F (Fin n))} {t₀ : Replace.Packet F}
    (m : t₀.1 = xs.length) (w : Fold.Read (orderTag n t₀) 0 xs)
    (l : ∀ i : Fin n, Pinned i (pins z i.val) (z.2 i.val) xs)
    (sum : ∀ i : Fin n, Pile.Sums i.val (z.2 i.val))
    (g : Ground n labels z)
    (t : ∀ i, TrueDepth (piles n z i)) (fees : Mem ℤ) (a : ℕ) :
    let y := emptyPage n a labels fees t₀
    y.heads = heads n z ∧ y.towers = cap n a z := by
  let y := emptyPage n a labels fees t₀
  have p (i : Fin n) :
      (y.line i.val).1 = pins z i.val ∧
      (y.line i.val).2.2 = canon (Archive.empty F n a) (z.2 i.val) := by
    have c : y.count = xs.length := m
    have d : y.width = n := rfl
    rw [Refill.File.line,d,tab_in _ _ i.isLt,c]
    exact (l i).reader w (g i) (t i) (sum i) fees a
  have v : y.width = n := rfl
  change y.heads = _ ∧ y.towers = _
  constructor
  · funext i
    rw [Refill.File.heads,heads,v]
    by_cases d : i < n
    · rw [tab_in _ _ d,tab_in _ _ d]
      exact (p ⟨i,d⟩).1
    rw [tab_out _ _ (le_of_not_gt d),tab_out _ _ (le_of_not_gt d)]
  funext i
  rw [Refill.File.towers,cap,v]
  by_cases d : i < n
  · rw [tab_in _ _ d,tab_in _ _ d]
    exact (p ⟨i,d⟩).2
  rw [tab_out _ _ (le_of_not_gt d),tab_out _ _ (le_of_not_gt d)]

set_option maxHeartbeats 220000 in
theorem read_piles
    (h : Rapid.Good n (Roll.layer z)) (g : Ground n labels z)
    (t : ∀ i, TrueDepth (piles n z i)) (fees : Mem ℤ) (a : ℕ) :
    let y := emptyPage n a labels fees (record (thin z))
    y.heads = heads n z ∧ y.towers = cap n a z := by
  obtain ⟨xs,⟨m,w⟩,l⟩ := pin_trace h
  rw [show record (thin z) = Collect.extract (Roll.layer z) from Splitter.strip_extract (Roll.layer z)]
  exact replay_piles m w l h.sums g t fees a

end NR15.Small.Screen
