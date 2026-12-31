import NR53.WallKit
import NR53.WallBank

/-! The same record address is used by the numerical routine and by
the decoder. Its sparse entries are charged in the area of the panels. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

section
variable {I : Type} {L st tip : I → ℕ} {m : Menu I n}
    {code : I → ℕ} {p : Index L m} {i j : Cell L m r}
    {d e : EndData F} {G : Matrix (Cell L m r) (Cell L m r) F}
    {P : Cell L m r → EndData F → Prop}

section
variable [Fintype I] [LinearOrder I]
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable {q : Kit F}
variable (h : Outlined st tip a Z P q) (e₀ : Interface code G q.1.1.2 P)

include h e₀

omit [DecidableEq F] in
theorem Outlined.built : Built (D) G (a+1) q.1 :=
  ⟨h.layers,h.size,fun j u i l => e₀.meet _ _ _ _ (h.low j u i) (h.high j u l)⟩

omit [DecidableEq F] in
theorem Outlined.prepared : Bands.Prepared L m st tip a Z G (build q) := by
  refine ⟨(h.built e₀).read,h.count,h.list,⟨code,e₀.unique,?_,?_⟩,h.inv⟩
  · intro j u i
    have l : (D).addr j i < (q.1.2 j).1 := by rw [h.size _ u.le];exact ((D).list j).lt i
    unfold build
    rw [down_at (h.layers.symm ▸ u : j < q.1.1.1) l]
    exact e₀.read _ _ (h.low j u i)
  · intro j u i
    have l : (D).addr (j+1) i < (q.1.2 (j+1)).1 := by
      rw [h.size _ u];exact ((D).list _).lt i
    unfold build
    rw [up_at (h.layers.symm ▸ u : j < q.1.1.1) l]
    exact e₀.read _ _ (h.high j u i)

omit [DecidableEq F] in
theorem Outlined.fits (bounds : (D).Bound b (a+1) r N)
    (cap : ∀ j ≤ a+1, (D).width j ≤ 12*N) (sz : a+1 ≤ r) :
    FitsKit q r N := by
  have pos : 0 < r := by omega
  refine ⟨pos,bounds.wide,h.layers.le.trans sz,?_,
    (h.built e₀).fee cap bounds.cells sz (pos.trans_le bounds.wide)⟩
  intro i hi
  have l := hi.trans h.layers.le
  rw [h.size i l]
  exact cap i l

end

/-! Recover the abstract lexicographic order by doubling just the
middle tier's last index. All scalar identifiers are ordinary array ranks. -/
section

def ordKey (p : Index L m) : I ×ₗ ℕ ×ₗ ℕ :=
  toLex (p.1,toLex (p.2.1.val,p.2.2.val))

abbrev Indexer (L : I → ℕ) (m : Menu I n) := Index L m → ℕ
variable {num : Indexer L m} {j₀ : ℕ}

variable [Fintype I] [LinearOrder I]
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable {q : Kit F}

def along (num : Indexer L m) : Prop :=
  ∀ {x y}, ordKey x < ordKey y → num x < num y

def indexAt (num : Indexer L m) (u : (B) (j₀+1)) :=
  2*num u.1.val + u.2.val.toNat

def tierOrd (u : (B) (j₀+1)) : (I ×ₗ ℕ ×ₗ ℕ) ×ₗ Bool :=
  toLex (tierKey u.1,u.2.val)

omit [Fintype I] [LinearOrder I] in
theorem tierOrd_inj : Function.Injective (@tierOrd n r a Z I L st tip m j₀) := by
  intro x y h
  obtain ⟨b,e⟩ := Prod.mk.inj (toLex.injective h)
  exact Prod.ext (tierKey_injective b) (Subtype.ext e)

theorem upper_order (h : along num) :
    ((bandOrder L m st tip a Z (j₀+1)).map (indexAt num)).Pairwise (· < ·) := by
  let : LinearOrder ((B) (j₀+1)) := LinearOrder.lift' tierOrd tierOrd_inj
  apply List.pairwise_map.mpr
  have e : (univ : Finset ((B) (j₀+1))).sort (· ≤ ·) = bandOrder L m st tip a Z (j₀+1) := rfl
  rw [← e]
  apply (univ.sortedLT_sort (α := (B) (j₀+1))).pairwise.imp
  intro x y a
  change tierOrd x < tierOrd y at a
  rcases Prod.Lex.toLex_lt_toLex.mp a with lt|⟨eq,bt⟩
  · have s := h (x := x.1.val) (y := y.1.val) lt
    unfold indexAt
    have l : x.2.val.toNat ≤ 1 := by cases x.2.val <;> decide
    omega
  · have e' : x.1 = y.1 := tierKey_injective eq
    have f : x.2.val.toNat < y.2.val.toNat := by
      change x.2.val < y.2.val at bt
      cases e₁ : x.2.val <;> cases e₂ : y.2.val <;> simp [e₁,e₂] at bt ⊢
      exact (by decide : ¬ true < false) bt
    unfold indexAt
    rw [e']
    exact Nat.add_lt_add_left f _

def middleAt (num : Indexer L m) (u : (B) (a+1) × (B) (a+1)) := num u.1.1.val

theorem middle_order (h : along num) :
    ((centralPairs L m st tip a Z).map (middleAt num)).Pairwise (· < ·) := by
  let : LinearOrder (Tier L m st tip a (a+1)) := LinearOrder.lift' tierKey tierKey_injective
  have e : ((univ : Finset (Tier L m st tip a (a+1))).sort (· ≤ ·)).map (centerPair Z) =
      centralPairs L m st tip a Z := rfl
  rw [← e,List.map_map,List.pairwise_map]
  apply (univ.sortedLT_sort (α := Tier L m st tip a (a+1))).pairwise.imp
  intro x y a
  exact h (x := x.val) (y := y.val) a

theorem base_order :
    ((bandOrder L m st tip a Z 0).map (fun i => (i.val:Fin r).val)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (Z.attach.sortedLT_sort).pairwise

end

/-! The bank stores possibly padded item lists. Every used position
has a unique rank in group, stage, and in-stage order. -/
section
variable {num : Indexer L m} {j₀ : ℕ} {bank : Bank F} {src : Source}
variable [Fintype I] [LinearOrder I]
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable {q : Kit F}

section

structure Stock (bank : Bank F) (num : Indexer L m) (code st tip : I → ℕ) : Prop where
  sort : along num
  here : ∀ i, i < bank.1.1 ∧ bank.1.2 i = true ↔ ∃ p, num p = i
  data : ∀ p, Info code st tip p (bank.2 (num p))

structure Starts (src : Source) (Z : Selection r) : Prop where
  dim : src.1 = r
  mask : ∀ i : Fin r, src.2 i.val = true ↔ i ∈ Z

theorem Starts.read (l : Starts src Z) :
    seqOf (roots src) = (bandOrder L m st tip a Z 0).map (fun i => (i.val:Fin r).val) := by
  apply ordered_eq base_order
  intro j
  rw [l.dim]
  constructor
  · rintro ⟨b,h⟩
    let i : ↥Z := ⟨⟨j,b⟩,(l.mask ⟨j,b⟩).mp h⟩
    exact ⟨i,((D).list 0).covers i,rfl⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨i.val.isLt,(l.mask _).mpr i.property⟩

variable (h : Stock bank num code st tip)
include h
omit [Fintype I] [Field F] [DecidableEq F] in
theorem Stock.active (a j i : ℕ) :
    i < bank.1.1 ∧ approved bank a j i = true ↔
      ∃ p : Tier L m st tip a j, num p.val = i := by
  simp only [approved,Bool.and_eq_true,← and_assoc,h.here]
  constructor
  · rintro ⟨⟨p,rfl⟩,u⟩
    exact ⟨⟨p,((h.data p).at_level _ _).mp u⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨⟨_,rfl⟩,((h.data p.val).at_level _ _).mpr p.property⟩

omit [Field F] [DecidableEq F] in
theorem Stock.mid :
    seqOf (midIds bank a) = (centralPairs L m st tip a Z).map (middleAt num) := by
  apply ordered_eq (middle_order h.sort)
  intro j
  rw [h.active]
  obtain ⟨_,all⟩ := centralPairs_spec L m st tip a Z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨centerPair Z p,(all _).mpr ⟨p,rfl⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,rfl⟩ := (all q).mp hq
    exact ⟨p,rfl⟩

omit [Field F] [DecidableEq F] in
theorem Stock.above (j : ℕ) :
    seqOf (upperIds bank a j) = (bandOrder L m st tip a Z (j+1)).map (indexAt num) := by
  apply ordered_eq (upper_order h.sort)
  intro i
  simp only [paired,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨b,hp,k⟩
    obtain ⟨p,eq⟩ := (h.active a (j+1) (i/2)).mp ⟨by omega,hp⟩
    have hy : j = a ∨ decide (i%2 = 1) = false := by simp;omega
    let y : (B) (j+1) := (p,⟨_,hy⟩)
    refine ⟨y,((D).list (j+1)).covers y,?_⟩
    change 2*num p.val + (decide (i%2 = 1)).toNat = i
    by_cases e : i%2 = 1 <;> simp [e] <;> omega
  · rintro ⟨⟨p,b,hb⟩,_,rfl⟩
    obtain ⟨bnd,act⟩ := (h.active a (j+1) _).mpr ⟨p,rfl⟩
    simp only [indexAt]
    have l : b.toNat ≤ 1 := by cases b <;> decide
    refine ⟨by omega,?_,?_⟩
    · rw [show (2*num p.val+b.toNat)/2 = num p.val by omega];exact act
    · rcases hb with h'|h'
      · exact Or.inl h'
      · subst b;exact Or.inr (by simp)

end

/-! Each support gives either a single index or two adjacent indices
in the central tier. The order of the latter is false then true. -/
section
local notation "q₀" => kit w bank a n src

omit [Fintype I] [LinearOrder I] [DecidableEq F] in
theorem ground_at :
    (q₀).1.2 0 = unitStripe w n (roots src) := by simp [kit,tab]

omit [Fintype I] [LinearOrder I] [DecidableEq F] in
theorem above_at {j : ℕ} (l : j < a+1) :
    (q₀).1.2 (j+1) = upperStripe w bank a (upperIds bank a j) := by
  simp [kit,sheets,tab,l];omega

variable (h : Stock bank num code st tip)
include h

omit [DecidableEq F] in
theorem Stock.size (start : Starts src Z) (j : ℕ) (l : j ≤ a+1) :
    ((q₀).1.2 j).1 = (D).width j := by
  cases j with
  | zero =>
    rw [ground_at]
    exact (count_seq (start.read (L := L) (m := m) (a := a) (st := st) (tip := tip))).symm
  | succ j =>
    rw [above_at l]
    exact (count_seq (h.above (Z := Z) (a := a) j)).symm

omit [DecidableEq F] in
theorem Stock.ends (j : ℕ) (l : j < a+1) (i : (B) (j+1)) :
    ((q₀).1.2 (j+1)).2 ((D).addr (j+1) i) =
      (showEnd w a (bank.2 (num i.1.val)) false,
      showEnd w a (bank.2 (num i.1.val)) (!i.2.val)) := by
  have e := h.above (Z := Z) (a := a) j
  have u := (D).list (j+1)
  have sz : (D).addr (j+1) i < (upperIds bank a j).1 := (u.lt i).trans_le (count_seq e).le
  rw [above_at l]
  simp only [upperStripe,tab,ite_eq_left sz,at_loc e u,makeEnds,indexAt]
  have b : i.2.val.toNat ≤ 1 := by cases i.2.val <;> decide
  rw [show (2*num i.1.val + i.2.val.toNat) / 2 = num i.1.val by omega,
      show (2*num i.1.val + i.2.val.toNat) % 2 = i.2.val.toNat by omega]
  cases i.2.val <;> rfl

omit [Field F] [DecidableEq F] in
theorem Stock.pairs :
    (D).Lists (a+1) (targets bank a).2 0 (centralPairs L m st tip a Z) := by
  intro i l
  let qs := centralPairs L m st tip a Z
  have e := h.mid (Z := Z) (a := a)
  have sz : i < (midIds bank a).1 := l.trans_le (count_seq e).le
  have u := h.above (Z := Z) (a := a) a
  have g := inverse_at u ((D).list (a+1))
  simp only [targets,mateIds,tab,Nat.zero_add,ite_eq_left sz,rank_at e i l]
  have b := (centralPairs_spec L m st tip a Z).2 qs[i] |>.mp (List.getElem_mem l)
  change (inverse (upperIds bank a a) (2*middleAt num qs[i]),
    inverse (upperIds bank a a) (2*middleAt num qs[i]+1)) = (D).addrPair (a+1) qs[i]
  obtain ⟨p,eq⟩ := b
  rw [eq]
  exact Prod.ext (g (centerPair Z p).1) (g (centerPair Z p).2)

end

end

end

/-! The reader interface specializes to the true cut outputs and
their graded form, with no need to enumerate the vector space. -/
section
variable {L : ShellGroup s Z t a → ℕ} {m : Menu (ShellGroup s Z t a) n}
    {code : ShellGroup s Z t a → ℕ} {z : Item F}
local notation "R₀" => readPorts s Z t a
local notation "A₀" => Ports.matrix (R₀) (gradedForm s Z t a (ds.map Step2.pivot))
local notation "st₀" => Ports.start (R₀)
local notation "tp₀" => tipBit s Z t a

def Wired (code : (Γ) → ℕ) (o : WallOutput s Z t a) (p : Cell L m r) (d : EndData F) :=
  Key code d p ∧ Codes s Z t a d.2 ((R₀).vector (atPort o.vector p))

theorem wires (h : HI.Capture.Ready s Z t a ds w) (inj : Function.Injective code) :
    Interface code (table (A₀) o.vector L m) w (Wired code o) := by
  refine ⟨inj,fun _ _ d => d.1.tag,?_⟩
  intro i j d e l u
  exact l.1.cell inj u.1 (f := o.vector) (A₀) (Codes.entry h l.2 u.2)

structure Actual (code : (Γ) → ℕ) (o : WallOutput s Z t a)
    (p : Index L m) (z : Item F) : Prop extends Info code (st₀) (tp₀) p z where
  bud : Codes s Z t a z.2.2.1 ((R₀).bud p.1)
  response : Codes s Z t a z.2.2.2 (safe o.vector p.1 (support p))

theorem Actual.serves {p : Index L m} (h : HI.Capture.Ready s Z t a ds w)
    (v : Actual code o p z) : Delivers (Wired code o) (st₀) w a p z := by
  refine ⟨⟨⟨rfl,v.refers⟩,?_⟩,⟨⟨rfl,rfl,v.refers.key,v.refers.rank⟩,?_⟩,
    v.start,v.refers.rank⟩
  · change Codes s Z t a (restrict w (2*a+1-z.1.1) (1-z.1.2) z.2.2.1) _
    rw [v.start,v.bit]
    exact Codes.graded (q := .inl p.1) h v.bud
  · change Codes s Z t a (restrict w (fromStart z+1) (outBit z) z.2.2.2) _
    simp only [fromStart,outBit,v.start,v.bit,v.refers.rank]
    exact Codes.graded (q := .inr (.inl (record o.vector p))) h v.response

theorem source_wire (h : HI.Capture.Ready s Z t a ds w)
    (i : ↥Z) : Wired code o (L := L) (m := m) (.inr (.inr i.val))
      (sourceEnd w n i.val) := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  let x : (Λ) := Sum.inl (unitRow n N i.val)
  have v : Both s Z t a x := HI.Capture.Port.unit _ i.property
  exact Codes.graded (q := .inr (.inr i.val)) h (codes_single v 1)

end

/-! Link the collected bank to every physical position of the root
stack. No table of preselected paths is part of a bank. -/
section
variable {I : Type} {L st tip : I → ℕ} {m : Menu I n}
    {code : I → ℕ} {p : Index L m} {i j : Cell L m r}
    {d e : EndData F} {G : Matrix (Cell L m r) (Cell L m r) F}
    {P : Cell L m r → EndData F → Prop}
variable {num : Indexer L m} {j₀ : ℕ} {bank : Bank F} {src : Source}
variable [Fintype I] [LinearOrder I]
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable {q : Kit F}
local notation "q₀" => kit w bank a n src

omit [DecidableEq F] in
theorem Stock.outline (h : Stock bank num code st tip) (l : Starts src Z)
    (units : ∀ i : ↥Z, P (.inr (.inr i.val)) (sourceEnd w n i.val))
    (items : ∀ p, Delivers P st w a p (bank.2 (num p))) :
    Outlined st tip a Z P (q₀) := by
  have e := l.read (L := L) (m := m) (a := a) (st := st) (tip := tip)
  have u := (D).list 0
  refine ⟨rfl,h.size l,?_,?_,count_seq h.mid,h.pairs,fun i => inverse_at e u i⟩
  · intro j hj
    cases j with
    | zero =>
      intro i
      have sz : (D).addr 0 i < (roots src).1 := (u.lt i).trans_le (count_seq e).le
      rw [ground_at]
      simp only [unitStripe,tab,ite_eq_left sz]
      rw [at_loc e u i]
      exact units i
    | succ j =>
      intro i
      rw [h.ends j (Nat.lt_of_succ_lt hj) i]
      exact (items i.1.val).located false
  · intro j hj i
    rw [h.ends j hj i]
    exact (items i.1.val).located (!i.2.val)

end

end NR53.Ladder.Wall
