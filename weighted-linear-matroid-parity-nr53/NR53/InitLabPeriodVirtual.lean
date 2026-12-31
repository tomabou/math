import NR53.InitLabPeriodNumerical
import NR53.PrefixCell
import NR53.BandsTree

/-! A virtual positive edge is a single saved frame over a zero-height cell. The ordinary scalar push provisions its data and maintained sums. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}

def zeroTable (F : Type) [Field F] : Data F :=
  ((0,0),fun _ => 0,fun _ _ => 0,fun _ => 0)

def virtualPile (F : Type) [Field F] (i b t : ℕ) :=
  Pile.add (blankPile F) t b 0 (zeroTable F) i

theorem virtual_depth (i b : ℕ) (w : 0 < t) : TrueDepth (virtualPile F i b t) :=
  TrueDepth.add (x:=blankPile F) ⟨by simp [blankPile],by simp [TrueBelow,blankPile]⟩ w _ _ _ _

theorem virtual_sums (i b t : ℕ) : Pile.Sums i (virtualPile F i b t) :=
  Pile.Sums.add (h:=blankPile F) (.empty rfl) _ _ _ _

theorem fixed_virtual {i b t : X → ℕ} (v : Fixed F b) (e : Fixed F t) :
    Fixed F (fun x => virtualPile F (i x) (b x) (t x)) := by
  have z := Fixed.num (F:=F) (X:=X) 0
  have f := Fixed.lit (F:=F) (X:=X) 0
  have d := (z.pair z).pair (z.empty.pair (f.empty.empty.pair f.empty))
  have frame := z.pair (v.pair (f.pair (d.pair (z.pair (z.pair f)))))
  have g := Fixed.var (F:=F) (X:=X)
  exact (e.pair ((z.inc (.num 1)).pair ((g.seq blank_cost).snd.snd.put z frame))).congr (by
    intro x
    simp [virtualPile,Pile.add,Pile.accumulate,Pile.prefixAt,blankPile,zeroTable])

def virtualPlate (F : Type) [Field F] (L : Set (Fin n)) (p s : Fin n → ℤ) (b : Fin n) :
    Plate F n :=
  ⟨fun i => if i ∈ L then b else i,0,0,by intro x;simp,
    fun _ => blankPile F,p,fun _ => leaf F p s b L⟩

theorem virtual_centers (u : b ∈ L) :
    centers (virtualPlate F L p s b).pin L = {b} := by
  ext i
  by_cases w : i ∈ L
  · simp [virtualPlate,centers,w,eq_comm]
  simp [centers,w,show i ≠ b from fun e => w (e.symm ▸ u)]

theorem virtual_cell (u : b ∈ L) : (virtualPlate F L p s b).cell b = L := by
  ext i
  by_cases w : i ∈ L
  · simp [Plate.cell,virtualPlate,w]
  simp [Plate.cell,virtualPlate,w,show i ≠ b from fun e => w (e.symm ▸ u)]

/-! The single child has identity exposure. The relation preserves the original weight on every allowed exterior product. -/
theorem virtual_expose {v : Ext F (Fin n → F)} (a : OnAxes L v) :
    (virtualPlate F L p s b).expose b v = v := by
  rw [Plate.expose,no_contact a (A:=matrixForm (virtualPlate F L p s b).alt)
    (fun _ _ _ _ => by rw [matrix_at];rfl)]
  exact a.fixed (fun i _ => by rw [Plate.axis_at];simp [virtualPlate])

theorem virtual_inside (u : b ∈ L) (o : ∀ i, s i % 2 = 1) :
    (virtualPlate F L p s b).Inside s b L (leaf F p s b L) := by
  have v := virtual_centers (p:=p) (s:=s) (F:=F) u
  refine ⟨?_,?_,rfl,fun _ _ e => (e rfl).elim,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ e => (e rfl).elim,?_⟩
  · intro i g
    rw [v,Set.mem_singleton_iff]
    exact ite_eq_left g
  · intro i g
    rw [v,Set.mem_singleton_iff] at g
    subst i
    exact (virtual_cell u).le
  · rw [v]
    let P := leaf F p s b L
    let z := virtualPlate F L p s b
    change Related (Join (fun _ : Fin n => P) {b}) P (z.expose b)
    rw [only_one (P:=fun _ : Fin n => P) (k:=b) (leaf_exposed o).empty]
    have e (x) (w : ℤ) (m : Wedge.Raw P w x) : z.expose b x = x := by
      obtain ⟨_,_,f⟩ := m
      exact virtual_expose (leaf_place u f)
    intro w x
    constructor
    · intro m;exact ⟨x,m,e x w m⟩
    rintro ⟨y,m,rfl⟩
    rwa [e y w m]

theorem virtual_points (F : Type) [Field F] (L : Set (Fin n)) (p s : Fin n → ℤ)
    (b : Fin n) (t : ℕ) :
    (virtualPlate F L p s b).Points (fun i => virtualPile F i.val b.val t) L := by
  refine ⟨fun _ _ => Nat.zero_lt_succ _,fun _ _ => Pile.previous _ _ _ _ _ _,
    ?_,?_,?_⟩
  · intro i g
    simp [virtualPile,virtualPlate,g]
  · intro i _
    simp [virtualPile,virtualPlate]
  intro i _ j _
  simp [virtualPile,virtualPlate,zeroTable,Front.edge]

/-! Stretching the pivot changes the two prices in each leaf response by opposite amounts. All positive lengths support exactly the same shelf. -/
theorem virtual_family (p s : Fin n → ℤ) (b : Fin n) (L : Set (Fin n)) (l : ℤ) :
    leaf F p s b L = leaf F (stretch p b l) s b L := by
  apply leaf_eq
  intro i _ v
  simp only [stretch,ite_eq_right v.symm,ite_true]
  ring

theorem virtual_shelf (u : b ∈ L) (e : ∃ i ∈ L, i ≠ b) (o : ∀ i, s i % 2 = 1)
    (p : Fin n → ℤ) (v : 0 < t) :
    Shelf s (stretch p b t) (fun i => virtualPile F i.val b.val t) b L (leaf F p s b L) := by
  refine .high u e v (fun _ _ => rfl) (fun _ _ => rfl) (virtual_points F L p s b t)
    (virtual_inside u o) ?_ (leaf_place u) ?_
  · intro j w
    rw [virtual_centers u,Set.mem_singleton_iff] at w
    subst j
    rw [virtual_cell u]
    exact .flat u e (fun _ _ => rfl) rfl
  intro j _
  rw [virtual_family p s b L (j:ℤ)]
  exact leaf_exposed o

theorem virtual_tree (u : b ∈ L) (g : Phys.binary γ L) (t : ℕ) :
    Bands.Tree γ (fun i => virtualPile F i.val b.val t) L b := by
  let h := fun i : Fin n => virtualPile F i.val b.val t
  have e (j : Fin n) (w : (childAt h L j).Nonempty) :
      b = j ∧ childAt h L j = L := by
    obtain ⟨i,v,y⟩ := w
    have f : b = j := Fin.ext (by simpa [h,virtualPile] using y)
    exact ⟨f,by ext k;simp [h,childAt,virtualPile,f]⟩
  refine .more u g (fun _ _ => Nat.zero_lt_succ _) ?_ ?_ ?_
  · intro i _
    simp [virtualPile]
  · intro j z
    obtain ⟨rfl,c⟩ := e _ z
    rw [c]
    exact .flat u g (fun _ _ => rfl)
  rintro j ⟨i,_,a,_⟩ _
  exact .inl (e _ ⟨i,a⟩).1.symm

end NR53.Branched.Rescan.Period
