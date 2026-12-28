import GMP

/-!
# The unique maximum in the nineteen-vertex example

Labels 0 to 14 are C D G X Z V A B F E L Y U W N in `docs/TwoUpdates.md`.
Letters a to j of the vertex set denote numbers 9 to 18. The proof
uses a designated edge of each pair and the triangles 01a and 056.
It does not require a particular sequence of successful extensions.
We compute both preliminary masks by a suffix argument and infer the
final masks from uniqueness and the uniform solver's verified contract.
-/

namespace GMP.Nineteen

open Finset Instance

def data : Array ℕ := #[
  0,1,0,2,   0,3,0,4,    0,7,0,6,
  0,9,0,10,  0,11,0,12,  0,13,0,14,
  6,5,1,9,   6,5,0,2,    0,5,0,3,
  0,4,0,1,   5,8,0,7,    0,10,0,11,
  0,12,0,13, 15,16,0,14, 17,18,0,9]

def G := Endpoints.graph (by decide : Endpoints.Valid 19 15 data)

def win : Finset (Fin 15) := {7,8,9,10,11,12,13,14}

def answer : Array Bool :=
  #[false,false,false,false,false,false,false,true,true,true,true,true,true,true,true]

/-- The only edge lacking a private leaf in the full selection is F₀ = 05. -/
private def tip (e : Fin 15 × Bool) :=
  if e = (7,false) then (G.edge e).1 else (G.edge e).2

theorem feasible : G.Feasible win := by
  have leaf : ∀ e : Fin 15 × Bool, e.1 ∈ win → e ≠ (8,false) →
      ∀ f : Fin 15 × Bool, f.1 ∈ win →
        G.endsAt f (tip e) = if f = e then 1 else 0 := by decide
  intro S h ne
  by_cases hex : ∃ e ∈ S, e ≠ (8,false)
  · obtain ⟨e,he,diff⟩ := hex
    refine ⟨tip e,?_⟩
    have eq (f) (hf : f ∈ S) :=
      leaf e (mem_positions.mp (h he)) diff f (mem_positions.mp (h hf))
    rw [degree,sum_congr rfl eq]
    simp [he]
  have eq : S = {(8,false)} := by
    push Not at hex
    obtain ⟨e,he⟩ := ne
    exact Subset.antisymm (fun f hf => mem_singleton.mpr (hex f hf))
      (singleton_subset_iff.mpr ((hex e he) ▸ he))
  rw [eq]
  exact ⟨5,by decide⟩

/-- Use the first edge for C through B and the second for F through N. -/
private def key (i : Fin 15) := G.edge (i,decide (8 ≤ i.val))

variable {T : Finset (Fin 15)}

private theorem distinct (h : G.Feasible T) (i j : Fin 15) (a b : Bool)
    (ne : i ≠ j) (same : G.edge (i,a) = G.edge (j,b)) (hi : i ∈ T) (hj : j ∈ T) :
    False := by
  have equal : G.incidence (i,a) = G.incidence (j,b) := by
    funext v
    simp only [incidence,endsAt,same]
  exact ne (congrArg Prod.fst ((G.independent_of_forest h).injOn
    (mem_positions.mpr hi) (mem_positions.mpr hj) equal))

private theorem size (h : G.Feasible T) : (T.image key).card = T.card := by
  apply card_image_iff.mpr
  intro i hi j hj eq
  by_contra ne
  exact distinct h i j (decide (8 ≤ i.val)) (decide (8 ≤ j.val)) ne eq hi hj

private theorem cover (T : Finset (Fin 15)) : T.image key ⊆ win.image key := by
  have all : ∀ i : Fin 15, key i ∈ win.image key := by decide
  exact image_subset_iff.mpr fun i _ => all i

theorem upper (h : G.Feasible T) : T.card ≤ 8 := by
  rw [← size h]
  exact (card_le_card (cover T)).trans (by decide)

theorem maximum : G.Maximum win :=
  ⟨feasible,fun _ h => (upper h).trans (by decide)⟩

private theorem triangle (h : G.Feasible T) (x y z : Fin 15 × Bool)
    (bad : ∀ v, G.degree {x,y,z} v ≠ 1) (hx : x.1 ∈ T) (hy : y.1 ∈ T) (hz : z.1 ∈ T) :
    False := by
  have sub : {x,y,z} ⊆ positions T := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_positions,hx,hy,hz,and_self]
  obtain ⟨v,hv⟩ := h _ sub ⟨x,mem_insert_self _ _⟩
  exact bad v hv

/-- Each key occurs at least once. The parallel and triangle constraints
then force all eight choices. -/
theorem unique (h : G.Maximum T) : T = win := by
  have all : T.image key = win.image key := by
    apply eq_of_subset_of_card_le (cover T)
    rw [size h.1,size feasible]
    exact h.2 win feasible
  have pick (i j : Fin 15) (good : i ∈ win)
      (only : ∀ x, key x = key i → x = i ∨ x = j) : i ∈ T ∨ j ∈ T := by
    have hkey := mem_image_of_mem key good
    rw [← all] at hkey
    obtain ⟨x,hx,eq⟩ := mem_image.mp hkey
    rcases only x eq with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  have w : 13 ∈ T := (pick 13 13 (by decide) (by decide)).elim id id
  have u := (pick 12 5 (by decide) (by decide)).resolve_right
    (distinct h.1 13 5 true true (by decide) rfl w)
  have y := (pick 11 4 (by decide) (by decide)).resolve_right
    (distinct h.1 12 4 false true (by decide) rfl u)
  have n := (pick 14 3 (by decide) (by decide)).resolve_right
    (distinct h.1 11 3 false true (by decide) rfl y)
  have ec := pick 9 0 (by decide) (by decide)
  have notA : 6 ∉ T := by
    intro a
    rcases ec with e | c
    · exact triangle h.1 (6,true) (14,true) (9,true) (by decide) a n e
    · exact triangle h.1 (6,true) (14,true) (0,false) (by decide) a n c
  have b := (pick 7 6 (by decide) (by decide)).resolve_right notA
  have e := ec.resolve_right (distinct h.1 7 0 true true (by decide) rfl b)
  have f := (pick 8 1 (by decide) (by decide)).resolve_right
    (distinct h.1 9 1 false true (by decide) rfl e)
  have l := (pick 10 2 (by decide) (by decide)).resolve_right
    (triangle h.1 (7,false) (8,false) (2,true) (by decide) b f)
  have sub : win ⊆ T := by
    simp only [win,insert_subset_iff,singleton_subset_iff,b,e,f,l,y,u,w,n,and_self]
  exact (eq_of_subset_of_card_le sub (maximum.2 T h.1)).symm

/-! ## The first improvement and its distance -/

def start : Finset (Fin 15) := {0,1,2,3,4,5}
def step : Finset (Fin 15) := {0,1,2,6,11,12,13}

private def score (S : Finset (Fin 15)) (i : Fin 15) : ℕ := if i ∈ S then 1 else 0

private theorem total (S : Finset (Fin 15)) :
    S.card =
      score S 0 + (score S 1 + (score S 2 + (score S 3 + (score S 4 + (score S 5 +
      (score S 6 + (score S 7 + (score S 8 + (score S 9 + (score S 10 +
      (score S 11 + (score S 12 + (score S 13 + score S 14))))))))))))) := by
  have eq : S.card = ∑ i, score S i := by
    simp [score,sum_ite_mem]
  rw [eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

private theorem kept (S : Finset (Fin 15)) :
    (start ∩ S).card =
      score S 0 + score S 1 + score S 2 + score S 3 + score S 4 + score S 5 := by
  have eq : (start ∩ S).card = ∑ i ∈ start, score S i := by
    simp [score,sum_ite_mem]
  rw [eq]
  simp [start,add_assoc]

private theorem cap_pair (h : G.Feasible T) (i j : Fin 15) (a b : Bool)
    (ne : i ≠ j) (same : G.edge (i,a) = G.edge (j,b)) :
    score T i + score T j ≤ 1 := by
  unfold score
  split_ifs <;> first | decide | exact (distinct h i j a b ne same ‹_› ‹_›).elim

private theorem cap_three (h : G.Feasible T) (x y z : Fin 15 × Bool)
    (bad : ∀ v, G.degree {x,y,z} v ≠ 1) :
    score T x.1 + score T y.1 + score T z.1 ≤ 2 := by
  have no := triangle h x y z bad
  unfold score
  split_ifs <;> first | decide | exact (no ‹_› ‹_› ‹_›).elim

/-- Lower-case letters are the inclusion indicators of the corresponding
pairs. The hypotheses give the constraints from parallel edges, then
triangles. -/
private theorem count_bound (c d g x z v a b f e l y u w n : ℕ)
    (retained : 4 ≤ c + d + g + x + z + v)
    (ab : a+b ≤ 1) (cb : c+b ≤ 1) (ce : c+e ≤ 1) (de : d+e ≤ 1) (df : d+f ≤ 1)
    (gl : g+l ≤ 1) (xn : x+n ≤ 1) (xy : x+y ≤ 1) (zy : z+y ≤ 1)
    (zu : z+u ≤ 1) (vu : v+u ≤ 1) (vw : v+w ≤ 1)
    (acx : a+c+x ≤ 2) (acn : a+c+n ≤ 2) (afg : a+f+g ≤ 2) (bfg : b+f+g ≤ 2) :
    c + (d + (g + (x + (z + (v + (a + (b + (f + (e + (l + (y + (u + (w + n))))))))))))) ≤ 6 := by
  have ends : z+y+u ≤ 1 := by
    by_cases hy : y = 0 <;> omega
  have middle : c+d+x+a+b+f+e+n ≤ 3 := by
    by_cases hc : c = 0
    · by_cases hd : d = 0
      · by_cases hf : f = 0 <;> omega
      · omega
    · by_cases ha : a = 0 <;> omega
  calc
    _ = (c+d+x+a+b+f+e+n) + (z+y+u) + (g+l) + (v+w) := by ac_rfl
    _ ≤ 3+1+1+1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add middle ends) gl) vw

/-- Replacing at most two of the initial choices cannot improve the size. -/
theorem blocked (h : G.Feasible T) (keeps : 4 ≤ (start ∩ T).card) : T.card ≤ 6 := by
  rw [kept] at keeps
  rw [total]
  exact count_bound (score T 0) (score T 1) (score T 2) (score T 3) (score T 4)
    (score T 5) (score T 6) (score T 7) (score T 8) (score T 9)
    (score T 10) (score T 11) (score T 12) (score T 13) (score T 14) keeps
    (cap_pair h 6 7 false false (by decide) rfl)
    (cap_pair h 0 7 true true (by decide) rfl)
    (cap_pair h 0 9 false true (by decide) rfl)
    (cap_pair h 1 9 true false (by decide) rfl)
    (cap_pair h 1 8 false true (by decide) rfl)
    (cap_pair h 2 10 false true (by decide) rfl)
    (cap_pair h 3 14 false true (by decide) rfl)
    (cap_pair h 3 11 true false (by decide) rfl)
    (cap_pair h 4 11 false true (by decide) rfl)
    (cap_pair h 4 12 true false (by decide) rfl)
    (cap_pair h 5 12 false true (by decide) rfl)
    (cap_pair h 5 13 true true (by decide) rfl)
    (cap_three h (6,true) (0,false) (3,false) (by decide))
    (cap_three h (6,true) (0,false) (14,true) (by decide))
    (cap_three h (6,false) (8,false) (2,true) (by decide))
    (cap_three h (7,false) (8,false) (2,true) (by decide))

def changes (S T : Finset (Fin 15)) : ℕ := (S \ T).card + (T \ S).card

theorem lower (h : G.Feasible T) (size : 7 ≤ T.card) : 7 ≤ changes start T := by
  have small : (start ∩ T).card < 4 :=
    lt_of_not_ge fun h4 => (Nat.not_le_of_lt size) (blocked h h4)
  have a := card_sdiff_add_card_inter start T
  have b := card_sdiff_add_card_inter T start
  rw [inter_comm] at b
  have six : start.card = 6 := by decide
  unfold changes
  omega

private theorem withLeaves (T : Finset (Fin 15)) (distinguished : Fin 15)
    (leaf : ∀ e : Fin 15 × Bool, e.1 ∈ T → ∀ f : Fin 15 × Bool, f.1 ∈ T →
      (e.1 = distinguished ∨ f.1 ≠ distinguished) →
      G.endsAt f (G.edge e).2 = if f = e then 1 else 0) :
    G.Feasible T := by
  intro S h ne
  have pick : ∃ e ∈ S, ∀ f ∈ S, e.1 = distinguished ∨ f.1 ≠ distinguished := by
    by_cases hex : ∃ e ∈ S, e.1 = distinguished
    · obtain ⟨e,he,eq⟩ := hex
      exact ⟨e,he,fun _ _ => .inl eq⟩
    obtain ⟨e,he⟩ := ne
    exact ⟨e,he,fun f hf => .inr fun eq => hex ⟨f,hf,eq⟩⟩
  obtain ⟨e,he,dom⟩ := pick
  refine ⟨(G.edge e).2,?_⟩
  have eq (f) (hf : f ∈ S) :=
    leaf e (mem_positions.mp (h he)) f (mem_positions.mp (h hf)) (dom f hf)
  rw [degree,sum_congr rfl eq]
  simp [he]

theorem first : G.Feasible start := withLeaves start 6 (by decide)

theorem improved : G.Feasible step := withLeaves step 6 (by decide)

theorem witness : start.card = 6 ∧ step.card = 7 ∧ changes start step = 7 := by decide

/-! ## Reversing the labels -/

/-- The same instance with the fifteen pairs in reverse order. -/
def backData : Array ℕ := #[
  17,18,0,9, 15,16,0,14, 0,12,0,13,
  0,10,0,11, 5,8,0,7,    0,4,0,1,
  0,5,0,3,   6,5,0,2,    6,5,1,9,
  0,13,0,14, 0,11,0,12,  0,9,0,10,
  0,7,0,6,   0,3,0,4,    0,1,0,2]

def H := Endpoints.graph (by decide : Endpoints.Valid 19 15 backData)

def backAnswer : Array Bool :=
  #[true,true,true,true,true,true,true,true,false,false,false,false,false,false,false]

private def flip (e : Fin 15 × Bool) : Fin 15 × Bool := (e.1.rev,e.2)

private theorem reversed : ∀ e, H.edge e = G.edge (flip e) := by decide

private theorem unflip : Function.Involutive flip := by
  rintro ⟨i,b⟩
  simp [flip]

private theorem pull {A B : Instance (Fin 19) (Fin 15)}
    (rel : ∀ e, A.edge e = B.edge (flip e)) (h : A.Feasible T) :
    B.Feasible (T.image Fin.rev) := by
  intro S sub ne
  have map : S.image flip ⊆ positions T := by
    refine image_subset_iff.mpr ?_
    intro e he
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_positions.mp (sub he))
    change i.rev = e.1 at eq
    apply mem_positions.mpr
    change e.1.rev ∈ T
    rwa [← eq,Fin.rev_rev]
  obtain ⟨v,hv⟩ := h _ map (ne.image flip)
  refine ⟨v,?_⟩
  rw [degree,sum_image unflip.injective.injOn] at hv
  simpa only [degree,endsAt,rel,unflip _] using hv

private theorem unreverse (e : Fin 15 × Bool) : G.edge e = H.edge (flip e) := by
  rw [reversed,unflip e]

private theorem countRev (S : Finset (Fin 15)) : (S.image Fin.rev).card = S.card :=
  card_image_of_injective S Fin.rev_injective

theorem backUnique (h : H.Maximum T) : T = win.image Fin.rev := by
  have maximal : G.Maximum (T.image Fin.rev) := by
    refine ⟨pull reversed h.1,fun S hS => ?_⟩
    rw [countRev,← countRev S]
    exact h.2 _ (pull unreverse hS)
  rw [← unique maximal]
  simp [image_image,Function.comp_def]

/-! ## The actual screen under the two label orders -/

section Scan

open Screen GMP.Execution GMP.Reduction.ArrayCode

private theorem projected {X Y : Type} (p : P X Y) (x : X) :
    (p.eval x).1 = (run p x).1 := rfl

/-- A feasible suffix maximal by inclusion is precisely what the screen
finds by trying labels from the end of the array. -/
theorem suffix_exact {n m : ℕ} {A : Instance (Fin n) (Fin m)} {J : Finset (Fin m)}
    (ok : A.Feasible J) (k : ℕ) (tail : ∀ p : Fin m, p ∈ J ↔ k ≤ p.val)
    (no : ∀ p ∉ J, ¬ A.Feasible (insert p J)) :
    (front.eval (GMP.encode A)).1 = ((GMP.encode A,GMP.mask J),full n m J.card) := by
  let selected (i : ℕ) := J.filter fun p => m - i ≤ p.val
  have starts : selected 0 = ∅ := by
    ext j
    simp [selected,Nat.not_le_of_lt j.isLt]
  have ends : selected m = J := by simp [selected]
  let init : State := ((GMP.encode A,m),(Greedy.start n).1,Array.replicate m false)
  let good (i : ℕ) (w : State) := w.1 = (GMP.encode A,m) ∧ Greedy.Snapshot A (selected i) w.2
  have zero : good 0 init := ⟨rfl,by rw [starts]; exact Greedy.initial A⟩
  have adv (i : ℕ) (hi : i < m) (w : State) (hw : good i w) :
      good (i+1) (run Screen.step (i,w)).1 ∧
        (run Screen.step (i,w)).2 ≤ 93+28*Time.width n := by
    obtain ⟨eq,prior⟩ := hw
    let p : Fin m := ⟨m-(i+1),by omega⟩
    have fresh : p ∉ selected i := fun h => by
      have := (mem_filter.mp h).2
      dsimp only [p] at this
      omega
    obtain ⟨next,cost⟩ := prior.offer fresh
    have formula : Greedy.next A (selected i) p = selected (i+1) := by
      have test : Driver.Serial.test A.matrix (insert p (selected i)) = true ↔
          A.Feasible (insert p (selected i)) :=
        (Driver.Serial.test_iff _ _).trans (A.feasible_iff_independent _).symm
      by_cases hp : p ∈ J
      · have yes := A.feasible_subset ok (insert_subset hp (filter_subset _ J) :
            insert p (selected i) ⊆ J)
        rw [Greedy.next,ite_eq_left (test.mpr yes)]
        ext j
        simp only [selected,mem_insert,mem_filter,tail,Fin.ext_iff]
        have kp := (tail p).mp hp
        dsimp only [p] at kp ⊢
        omega
      have stage : selected i = J := by
        ext j
        have kp := mt (tail p).mpr hp
        simp only [selected,mem_filter,tail]
        dsimp only [p] at kp
        omega
      have later : selected (i+1) = J := by
        ext j
        have kp := mt (tail p).mpr hp
        simp only [selected,mem_filter,tail]
        dsimp only [p] at kp
        omega
      have fail : ¬ A.Feasible (insert p (selected i)) := by rw [stage]; exact no p hp
      rw [Greedy.next,ite_eq_right (mt test.mp fail),stage,later]
    rw [formula] at next
    simp only [step_run,eq]
    refine ⟨⟨rfl,next⟩,?_⟩
    dsimp only [p] at cost
    omega
  obtain ⟨⟨same,bits,_⟩,_⟩ :=
    loop_bound (body := fun i z => run Screen.step (i,z)) good zero adv
  have hn : (GMP.encode A).1 = n := rfl
  have size : numPairs (GMP.encode A).2 = (m,3) := numPairs_encode A
  have f : (run scan (GMP.encode A)).1 = (GMP.encode A,GMP.mask J) := by
    simp only [scan,run_bind,pairs_run,size,run_output,Transfer.run,sweep,run_pipe,
      start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
    dsimp only [init] at same bits
    rw [same,bits,ends]
  obtain ⟨cert,_⟩ := check_run (GMP.encode A) J
  rw [hn] at cert
  refine (projected front (GMP.encode A)).trans ?_
  simp only [front,run_pipe,Cost.bind,f,cert]

end Scan

/-- The preliminary scan found `bits` but failed its cardinality test. -/
def PrefixMiss (x : Input) (bits : Array Bool) := (Screen.front.eval x).1 = ((x,bits),false)

theorem normal_scan : PrefixMiss (19,data) answer := by
  have no (p : Fin 15) (hp : p ∉ win) : ¬ G.Feasible (insert p win) := by
    intro yes
    apply Nat.not_succ_le_self win.card
    have bad := maximum.2 _ yes
    rwa [card_insert_of_notMem hp] at bad
  have ans : PrefixMiss (encode G) answer := by
    unfold PrefixMiss
    rw [suffix_exact feasible 7 (by decide) no,
        show mask win = answer by decide, show Screen.full 19 15 win.card = false by decide]
  have eq : encode G = (19,data) := Endpoints.roundtrip _
  exact (congrArg (fun x => PrefixMiss x answer) eq).mp ans

def prefixMask : Array Bool :=
  #[false,false,false,false,false,false,false,false,false,true,true,true,true,true,true]

theorem reverse_scan : PrefixMiss (19,backData) prefixMask := by
  let S := start.image Fin.rev
  have ok : H.Feasible S := pull unreverse first
  have no (p : Fin 15) (hp : p ∉ S) : ¬ H.Feasible (insert p S) := by
    intro yes
    have rich : 4 ≤ (start ∩ (insert p S).image Fin.rev).card := by
      refine le_trans (show 4 ≤ start.card by decide) (card_le_card (subset_inter ?_ ?_))
      · exact Subset.refl _
      intro i hi
      exact mem_image.mpr ⟨i.rev,mem_insert_of_mem (mem_image_of_mem _ hi),i.rev_rev⟩
    have bad := blocked (pull reversed yes) rich
    rw [countRev,card_insert_of_notMem hp,show S.card = 6 by decide] at bad
    exact (Nat.not_succ_le_self 6) bad
  have ans : PrefixMiss (encode H) prefixMask := by
    unfold PrefixMiss
    rw [suffix_exact ok 9 (by decide) no,
        show mask S = prefixMask by decide, show Screen.full 19 15 S.card = false by decide]
  have eq : encode H = (19,backData) := Endpoints.roundtrip _
  exact (congrArg (fun x => PrefixMiss x prefixMask) eq).mp ans

def Delegates (x : Input) : Prop := Screen.probe x = none ∧
    ∀ p : GraphicCode, ((Screen.compile p).eval x).1 = (p.eval x).1

private theorem forward {x : Input} {bits : Array Bool} (h : PrefixMiss x bits) :
    Delegates x := by
  unfold PrefixMiss at h
  refine ⟨?_,?_⟩
  · simp only [Screen.probe,Screen.observe,h,Bool.false_eq_true,ite_false]
  intro p
  rw [Screen.execution]
  simp only [h,Bool.false_eq_true,ite_false]

theorem miss : Delegates (19,data) := forward normal_scan

theorem backMiss : Delegates (19,backData) := forward reverse_scan

/-- In reverse order the solver must replace the prefix's candidate. -/
theorem changed : prefixMask ≠ backAnswer := by decide

/-! ## What the uniform solver returns -/

private theorem readback {m : ℕ} {a : Array Bool} (h : a.size = m) :
    mask (decode m a) = a := by
  refine Array.ext (by simp [h]) ?_
  intro i _ hi
  simp [mask,Array.getElem?_eq_getElem hi]

private theorem prediction {C : ℝ} (p : GraphicCode)
    (h : Meets C G (Execution.erase (p.eval (encode G)))) :
    (p.eval (19,data)).1 = answer := by
  have eq : encode G = (19,data) := Endpoints.roundtrip _
  have known : (p.eval (encode G)).1 = answer :=
    (readback h.1).symm.trans ((congrArg mask (unique h.2.1)).trans (by decide))
  exact (congrArg (fun x => (p.eval x).1) eq).symm.trans known

private theorem backPrediction {C : ℝ} (p : GraphicCode)
    (h : Meets C H (Execution.erase (p.eval (encode H)))) :
    (p.eval (19,backData)).1 = backAnswer := by
  have eq : encode H = (19,backData) := Endpoints.roundtrip _
  have known : (p.eval (encode H)).1 = backAnswer :=
    (readback h.1).symm.trans ((congrArg mask (backUnique h.2.1)).trans (by decide))
  exact (congrArg (fun x => (p.eval x).1) eq).symm.trans known

def Uniform (p : GraphicCode) (C : ℝ) : Prop :=
  ∀ n m (H : Instance (Fin n) (Fin m)), Meets C H (Execution.erase (p.eval (encode H)))

private theorem wrapped (spec : Screen.Guaranteed) :
    ∃ (p : GraphicCode) (C : ℝ), 0 ≤ C ∧ Uniform (Screen.compile p) C := by
  obtain ⟨p,C,nn,run⟩ := spec
  refine ⟨p,C,nn,?_⟩
  intro n m H
  obtain ⟨z,⟨eq,len,ok,price,_⟩,_⟩ := run n m H
  rw [eq]
  exact ⟨len,ok,price⟩

private theorem inside {x : Input} {a : Array Bool} {C : ℝ}
    (p : GraphicCode) (del : Delegates x) (h : Uniform (Screen.compile p) C)
    (good : ∀ q : GraphicCode, Uniform q C → (q.eval x).1 = a) :
    ((Screen.compile p).eval x).1 = a ∧ (p.eval x).1 = a := by
  have eq := good (Screen.compile p) h
  exact ⟨eq,(del.2 p).symm.trans eq⟩

/-- One uniform solver. On each of the two input orders both the whole
program and its continuation return the corresponding literal mask. -/
theorem output :
    ∃ (p : GraphicCode) (C : ℝ), 0 ≤ C ∧ Uniform (Screen.compile p) C ∧
      (((Screen.compile p).eval (19,data)).1 = answer ∧
        (p.eval (19,data)).1 = answer) ∧
      (((Screen.compile p).eval (19,backData)).1 = backAnswer ∧
        (p.eval (19,backData)).1 = backAnswer) := by
  obtain ⟨p,C,nn,h⟩ := wrapped GMP.screened
  exact ⟨p,C,nn,h,inside (C := C) p miss h
    (fun q hq => prediction (C := C) q (hq 19 15 G)),
    inside (C := C) p backMiss h
      (fun q hq => backPrediction (C := C) q (hq 19 15 H))⟩

#print axioms unique
#print axioms lower
#print axioms reverse_scan
#print axioms output

/-! ## An executable certificate in both input orders -/

/-- The winning forest has three components. Two steps reach the chosen
root of each component, including from 6 and 8 via vertex 5. -/
private def parent (x : Fin 19) : Fin 19 :=
  if x.val < 15 then (if x = 6 ∨ x = 8 then 5 else 0)
  else if x.val < 17 then 15 else 17

theorem spanHit :
    ((SpanCheck.front false).eval (19,data)).1 = (((19,data),answer),true) := by
  have eq : encode G = (19,data) := Endpoints.roundtrip _
  have spans : SpanCheck.Spans G win := SpanCheck.spans_of_parent parent 2 (by decide) (by decide)
  have chosen : (Screen.front.eval (encode G)).1.1.2 = mask win := by
    have h := normal_scan
    unfold PrefixMiss at h
    rw [eq,h]
    decide
  have out := SpanCheck.hit_descending chosen spans
  rwa [eq,show mask win = answer by decide] at out

theorem backSpanHit :
    ((SpanCheck.front true).eval (19,backData)).1 = (((19,backData),backAnswer),true) := by
  have eq : encode H = (19,backData) := Endpoints.roundtrip _
  have spans : SpanCheck.Spans H (win.image Fin.rev) :=
    SpanCheck.spans_of_parent parent 2 (by decide) (by decide)
  have out := SpanCheck.hit_ascending 8 (by decide) (pull unreverse feasible) spans
  rwa [eq,show mask (win.image Fin.rev) = backAnswer by decide] at out

#print axioms spanHit
#print axioms backSpanHit

/-- Execute both orders, including the missed first choice on the
reversed graph. Count the two dispatch events even on a miss. -/
private def throughGuard (up : Bool) (a : Array ℕ) : Array Bool × Bool × ℕ :=
  let z := (SpanCheck.front up).eval (19,a)
  (z.1.1.2,z.1.2,z.2.length + 2)

#guard throughGuard false data == (answer,true,3541)
#guard throughGuard false backData == (prefixMask,false,3360)
#guard throughGuard true backData == (backAnswer,true,3481)
#guard throughGuard true data == (mask start,false,3300)

private theorem stopOnHit {f : Shortcut.Check} {x : Input} {bits : Array Bool}
    (known : (f.eval x).1 = ((x,bits),true)) (tail : List Shortcut.Check) :
    (Shortcut.probe (f :: tail) x).1 = .inl bits := by
  rw [Shortcut.probe]
  simp only [known,ite_true]

private theorem nextOnMiss {f : Shortcut.Check} {x : Input} {bits : Array Bool}
    (known : (f.eval x).1 = ((x,bits),false)) (tail : List Shortcut.Check) :
    (Shortcut.probe (f :: tail) x).1 = (Shortcut.probe tail x).1 := by
  rw [Shortcut.probe]
  simp only [known,Bool.false_eq_true,ite_false]

/-- Neither input needs a later stopping test or the continuation. -/
theorem shortcutHits (more : List Shortcut.Check) :
    (Shortcut.probe (Shortcut.stages more) (19,data)).1 = .inl answer ∧
    (Shortcut.probe (Shortcut.stages more) (19,backData)).1 = .inl backAnswer := by
  have left := normal_scan
  have right := reverse_scan
  unfold PrefixMiss at left right
  let last := SpanCheck.front true :: more
  let tail := SpanCheck.front false :: last
  unfold Shortcut.stages
  constructor
  · exact (nextOnMiss left tail).trans (stopOnHit spanHit last)
  refine (nextOnMiss right tail).trans ?_
  obtain ⟨J,_,⟨b,_,yes,res⟩,_⟩ := SpanCheck.front_spec false H
  rw [show encode H = (19,backData) from Endpoints.roundtrip _] at res
  cases b
  · exact (nextOnMiss res last).trans (stopOnHit backSpanHit more)
  rw [backUnique (yes rfl),show mask (win.image Fin.rev) = backAnswer by decide] at res
  exact stopOnHit res last

private theorem exactDispatch {fs : List Shortcut.Check} {x : Input} {bits : Array Bool}
    (p : GraphicCode) (out : (Shortcut.probe fs x).1 = .inl bits) :
    (Shortcut.compile fs p).Executes x (bits,(Shortcut.probe fs x).2) := by
  refine Shortcut.hit ?_ p
  exact Prod.ext out rfl

/-- The masks and the observer's full traces are executions of the
composed program, for every later list and every continuation. -/
theorem shortcutExec (more : List Shortcut.Check) (p : GraphicCode) :
    let fs := Shortcut.stages more
    (Shortcut.compile fs p).Executes (19,data) (answer,(Shortcut.probe fs (19,data)).2) ∧
    (Shortcut.compile fs p).Executes (19,backData)
      (backAnswer,(Shortcut.probe fs (19,backData)).2) := by
  obtain ⟨left,right⟩ := shortcutHits more
  exact ⟨exactDispatch p left,exactDispatch p right⟩

#print axioms shortcutExec

#guard (Shortcut.probe (Shortcut.stages []) (19,data)).2.length == 5753
#guard (Shortcut.probe (Shortcut.stages []) (19,backData)).2.length == 8945

/-- Both event lists are already fixed when the optional tail is empty. -/
theorem fixedTraces (more : List Shortcut.Check) (p : GraphicCode) :
    let fs := Shortcut.stages more
    let early := Shortcut.stages []
    (Shortcut.compile fs p).Executes (19,data) (answer,(Shortcut.probe early (19,data)).2) ∧
    (Shortcut.compile fs p).Executes (19,backData)
      (backAnswer,(Shortcut.probe early (19,backData)).2) := by
  have cat : Shortcut.compile (Shortcut.stages more) p =
      Shortcut.compile (Shortcut.stages []) (Shortcut.compile more p) := rfl
  dsimp only
  rw [cat]
  exact shortcutExec [] (Shortcut.compile more p)

#print axioms fixedTraces

end GMP.Nineteen

/-!
## A changed endpoint forces a restart after one allowed extension

Replace the first edge of U by 3d. The seven-pair set below
differs from the starting solution on four labels in the shell.
Keeping the shell at this height precludes a second gain, yet a
new solution of distance seven exists. Which central record the
search tries first is a choice, not part of the claim.
-/

namespace GMP.Nineteen.Revisit

open Finset Instance

abbrev Selection := Finset (Fin 15)
abbrev Position := Fin 15 × Bool
abbrev Network := Instance (Fin 19) (Fin 15)

def altered := data.set 48 3 (by decide)
def R := Endpoints.graph (by decide : Endpoints.Valid 19 15 altered)
def middle : Selection := {2,3,4,7,9,12,13}
def block : Selection := {0,1,6,7,8,9}
def height (T : Selection) : ℕ := changes (start ∩ block) (T ∩ block)

variable {T : Selection}

/-- Except when U and Z coexist, the change merely moves an edge
whose leaf d is available. -/
private theorem adjust (A B : Network)
    (agree : ∀ e, e ≠ (12,false) → A.edge e = B.edge e)
    (leaf : ∀ e : Position, e.1 ≠ 4 →
      B.endsAt e 12 = if e = (12,false) then 1 else 0)
    (free : 12 ∈ T → 4 ∉ T) (h : A.Feasible T) : B.Feasible T := by
  intro S sub ne
  by_cases hu : (12,false) ∈ S
  · have hz := free (mem_positions.mp (sub hu))
    refine ⟨12,?_⟩
    have point (e : Position) (he : e ∈ S) :
        B.endsAt e 12 = if e = (12,false) then 1 else 0 :=
      leaf e (fun eq => hz (eq ▸ mem_positions.mp (sub he)))
    rw [degree,sum_congr rfl point]
    simp [hu]
  obtain ⟨v,one⟩ := h S sub ne
  refine ⟨v,?_⟩
  have eq : A.degree S v = B.degree S v := by
    apply sum_congr rfl
    intro e he
    simp only [endsAt,agree e (fun bad => hu (bad ▸ he))]
  exact eq.symm.trans one

theorem moved (free : 12 ∈ T → 4 ∉ T) : R.Feasible T ↔ G.Feasible T :=
  ⟨adjust R G (by decide) (by decide) free,adjust G R (by decide) (by decide) free⟩

theorem first_forest : R.Feasible start := (moved (by decide)).mpr Nineteen.first
theorem last_forest : R.Feasible win := (moved (by decide)).mpr feasible

private def outer (e : Position) : Prop :=
  e = (7,false) ∨ e = (12,false) ∨ e = (13,false)

private def point (e : Position) := if e = (12,false) then (3 : Fin 19) else (R.edge e).2

/-- The three pendant edges at vertices 5, 3 and h leave a star. -/
theorem during : R.Feasible middle := by
  have leaf : ∀ e : Position, e.1 ∈ middle → ∀ f : Position, f.1 ∈ middle →
      (outer e ∨ ¬ outer f) → R.endsAt f (point e) = if f = e then 1 else 0 := by
    unfold outer
    decide
  intro S sub ne
  have pick : ∃ e ∈ S, ∀ f ∈ S, outer e ∨ ¬ outer f := by
    by_cases hex : ∃ e ∈ S, outer e
    · obtain ⟨e,he,ok⟩ := hex
      exact ⟨e,he,fun _ _ => Or.inl ok⟩
    obtain ⟨e,he⟩ := ne
    exact ⟨e,he,fun f hf => Or.inr (fun out => hex ⟨f,hf,out⟩)⟩
  obtain ⟨e,he,dom⟩ := pick
  refine ⟨point e,?_⟩
  have eq (f) (hf : f ∈ S) := leaf e (mem_positions.mp (sub he)) f
    (mem_positions.mp (sub hf)) (dom f hf)
  rw [degree,sum_congr rfl eq]
  simp [he]

private theorem parallel (h : R.Feasible T) (x y : Position)
    (diff : x.1 ≠ y.1) (eq : R.edge x = R.edge y) (hx : x.1 ∈ T) (hy : y.1 ∈ T) :
    False := by
  have equal : R.incidence x = R.incidence y := by
    funext v
    simp only [incidence,endsAt,eq]
  exact diff (congrArg Prod.fst ((R.independent_of_forest h).injOn
    (mem_positions.mpr hx) (mem_positions.mpr hy) equal))

private theorem cycle (h : R.Feasible T) (x y z : Position)
    (bad : ∀ v, R.degree {x,y,z} v ≠ 1) (hx : x.1 ∈ T) (hy : y.1 ∈ T) (hz : z.1 ∈ T) :
    False := by
  have sub : {x,y,z} ⊆ positions T := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_positions,hx,hy,hz,and_self]
  obtain ⟨v,hv⟩ := h _ sub ⟨x,mem_insert_self _ _⟩
  exact bad v hv

private theorem excludes (h : R.Feasible T) (hu : 12 ∈ T) (hz : 4 ∈ T) :
    1 ∉ T ∧ 8 ∉ T ∧ 5 ∉ T ∧ 11 ∉ T :=
  ⟨cycle h (12,false) (4,true) (1,false) (by decide) hu hz,
   cycle h (12,false) (4,true) (8,true) (by decide) hu hz,
   parallel h (12,true) (5,false) (by decide) rfl hu,
   parallel h (4,false) (11,true) (by decide) rfl hz⟩

/-- With U and Z present, the D,F class is absent. The remaining
seven designated edges bound the total even for simultaneous gains. -/
private def assigned (i : Fin 15) := R.edge (i,decide (8 ≤ i.val))

private theorem limited (h : R.Feasible T) (hu : 12 ∈ T) (hz : 4 ∈ T) : T.card ≤ 7 := by
  have inj : (T.image assigned).card = T.card := by
    apply card_image_iff.mpr
    intro i hi j hj eq
    by_contra ne
    exact parallel h (i,decide (8 ≤ i.val)) (j,decide (8 ≤ j.val)) ne eq hi hj
  obtain ⟨d,f,_⟩ := excludes h hu hz
  have cover : ∀ i : Fin 15, i ≠ 1 → i ≠ 8 → assigned i ∈ (win.erase 8).image assigned :=
    by decide
  have sub : T.image assigned ⊆ (win.erase 8).image assigned :=
    image_subset_iff.mpr fun i hi =>
      cover i (fun eq => d (eq ▸ hi)) (fun eq => f (eq ▸ hi))
  rw [← inj]
  exact (card_le_card sub).trans (by decide)

/-- Every feasible set of eight or more labels is the displayed optimum. -/
theorem forced (h : R.Feasible T) (eight : 8 ≤ T.card) : T = win := by
  have no : 12 ∈ T → 4 ∉ T := fun hu hz =>
    Nat.not_succ_le_self 7 (eight.trans (limited h hu hz))
  exact Nineteen.unique ⟨(moved no).mp h,fun _ good => (upper good).trans eight⟩

theorem optimal : R.Maximum win := by
  refine ⟨last_forest,?_⟩
  intro T h
  by_cases e : 8 ≤ T.card
  · rw [forced h e]
  exact le_trans (le_of_not_ge e) (by decide)

private theorem small (h : R.Feasible T) (hu : 12 ∈ T) (hz : 4 ∈ T)
    (keeps : 4 ≤ (start ∩ T).card) : T.card ≤ 6 := by
  obtain ⟨d,f,v,y⟩ := excludes h hu hz
  let K : Selection := {0,2,3,4}
  have cover : ∀ i ∈ start, i ≠ 1 → i ≠ 5 → i ∈ K := by decide
  have sub : start ∩ T ⊆ K := by
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact cover i a (fun eq => d (eq ▸ b)) (fun eq => v (eq ▸ b))
  have eq := eq_of_subset_of_card_le sub (le_trans (by decide : K.card ≤ 4) keeps)
  have kept : K ⊆ T := by
    rw [← eq]
    exact fun _ hi => (mem_inter.mp hi).2
  have c : 0 ∈ T := kept (by decide)
  have g : 2 ∈ T := kept (by decide)
  have x : 3 ∈ T := kept (by decide)
  have a : 6 ∉ T := fun ha => cycle h (6,true) (0,false) (3,false) (by decide) ha c x
  have b : 7 ∉ T := parallel h (0,true) (7,true) (by decide) rfl c
  have e : 9 ∉ T := parallel h (0,false) (9,true) (by decide) rfl c
  have l : 10 ∉ T := parallel h (2,false) (10,true) (by decide) rfl g
  have n : 14 ∉ T := parallel h (3,false) (14,true) (by decide) rfl x
  let J : Selection := {0,2,3,4,12,13}
  have test : ∀ i : Fin 15, i ∉ J →
      i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 14 := by decide
  have fit : T ⊆ J := by
    intro i hi
    by_contra fail
    rcases test i fail with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  exact (card_le_card fit).trans (by decide)

/-- The coexistence of U and Z does not create a short gain. -/
theorem distance (h : R.Feasible T) (gain : 7 ≤ T.card) : 7 ≤ changes start T := by
  by_cases no : 12 ∈ T → 4 ∉ T
  · exact lower ((moved no).mp h) gain
  push Not at no
  have few : (start ∩ T).card < 4 :=
    lt_of_not_ge fun keeps => Nat.not_succ_le_self 6 (gain.trans (small h no.1 no.2 keeps))
  have a := card_sdiff_add_card_inter start T
  have b := card_sdiff_add_card_inter T start
  rw [inter_comm] at b
  have six : start.card = 6 := by decide
  unfold changes
  omega

/-- A closed shell permits no further gain in this cumulative table.
A fresh search still has a tight improvement at the same length. -/
theorem restart :
    R.Feasible start ∧ R.Feasible middle ∧ R.Maximum win ∧
    start.card = 6 ∧ middle.card = 7 ∧ win.card = 8 ∧
    height middle = 4 ∧ height win = 5 ∧
    changes start middle = 7 ∧ changes middle win = 7 ∧ changes start win = 14 ∧
    (∀ T, R.Feasible T → start.card < T.card → 7 ≤ changes start T) ∧
    (∀ T, R.Feasible T → middle.card < T.card → T = win ∧ height middle < height T) := by
  refine ⟨first_forest,during,optimal,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,?_,?_⟩
  · intro T h gain
    exact distance h ((by decide : 7 ≤ start.card + 1).trans gain)
  intro T h gain
  have eq := forced h ((by decide : 8 ≤ middle.card + 1).trans gain)
  subst T
  exact ⟨rfl,by decide⟩

#print axioms restart

#guard (Reduction.ArrayCode.compress (19,altered)).1.2 == (19,altered)
#guard (Greedy.run (19,altered)).1 == GMP.mask start

end GMP.Nineteen.Revisit

/-!
## A length-seven example in the third regime

Forty spoke pairs use the new vertices 19 through 98. The last
two pairs connect the remaining components. The triangles on
vertices (0,19,21) and (0,23,25) show why at most forty of the
forty-two additional pairs can belong to a forest.
-/

namespace GMP.Nineteen.Revisit

open Finset Instance

abbrev Labels := Finset (Fin 57)
abbrev Place := Fin 57 × Bool

def keep : Fin 15 ↪ Fin 57 :=
  ⟨fun i => ⟨i.val,by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val 57) h)⟩

def embed : Fin 19 ↪ Fin 99 :=
  ⟨fun i => ⟨i.val,by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val 99) h)⟩

/-- Labels 15 through 54 supply two private leaves each. -/
def Full : Instance (Fin 99) (Fin 57) where
  edge := fun e =>
    if c : e.1.val < 15 then Prod.map embed embed (R.edge (⟨e.1.val,c⟩,e.2))
    else if small : e.1.val < 55 then
      (0,⟨2*e.1.val + e.2.toNat - 11,by
        have bit : e.2.toNat ≤ 1 := (by decide : ∀ b : Bool, b.toNat ≤ 1) _
        omega⟩)
    else if e.1.val = 55 then (if e.2 then (19,21) else (0,15))
    else (if e.2 then (23,25) else (0,17))

def fullData := (GMP.encode Full).2

#guard fullData == altered ++ #[
  0,19,0,20, 0,21,0,22, 0,23,0,24, 0,25,0,26, 0,27,0,28,
  0,29,0,30, 0,31,0,32, 0,33,0,34, 0,35,0,36, 0,37,0,38,
  0,39,0,40, 0,41,0,42, 0,43,0,44, 0,45,0,46, 0,47,0,48,
  0,49,0,50, 0,51,0,52, 0,53,0,54, 0,55,0,56, 0,57,0,58,
  0,59,0,60, 0,61,0,62, 0,63,0,64, 0,65,0,66, 0,67,0,68,
  0,69,0,70, 0,71,0,72, 0,73,0,74, 0,75,0,76, 0,77,0,78,
  0,79,0,80, 0,81,0,82, 0,83,0,84, 0,85,0,86, 0,87,0,88,
  0,89,0,90, 0,91,0,92, 0,93,0,94, 0,95,0,96, 0,97,0,98,
  0,15,19,21, 0,17,23,25]

def core (T : Labels) := univ.filter fun i => keep i ∈ T
def added (T : Labels) := T \ univ.map keep
def spokes : Labels := univ.filter fun i => 15 ≤ i.val ∧ i.val < 55
def includeSpokes (A : Selection) : Labels := A.map keep ∪ spokes
def length (A B : Labels) : ℕ := (A \ B).card + (B \ A).card

private theorem keep_ok (A : Selection) :
    R.Feasible A ↔ Full.Feasible (A.map keep) := by
  rw [← feasible_restrictLabels]
  exact R.feasible_embed_vertices _ embed (by decide) A

private theorem mem_core (T : Labels) (i : Fin 15) : i ∈ core T ↔ keep i ∈ T := by
  simp only [core,mem_filter,mem_univ,true_and]

theorem core_forest {T : Labels} (h : Full.Feasible T) : R.Feasible (core T) := by
  apply (keep_ok _).mpr
  apply Full.feasible_subset h
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact (mem_core T j).mp hj

private theorem core_count (T : Labels) :
    T.card = (core T).card + (added T).card := by
  have slice : (core T).map keep = T ∩ univ.map keep := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_inter.mpr ⟨(mem_core T j).mp hj,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩
    intro hi
    obtain ⟨inT,image⟩ := mem_inter.mp hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp image
    exact mem_map.mpr ⟨j,(mem_core T j).mpr inT,rfl⟩
  have sum := card_sdiff_add_card_inter T (univ.map keep)
  rw [← slice,card_map,add_comm] at sum
  exact sum.symm

private theorem triangle99 {T : Labels} (h : Full.Feasible T) (i j k : Fin 57)
    (none : ∀ v, Full.degree {(i,false),(j,false),(k,true)} v ≠ 1) :
    i ∉ T ∨ j ∉ T ∨ k ∉ T := by
  by_contra allChosen
  push Not at allChosen
  have sub : {(i,false),(j,false),(k,true)} ⊆ positions T := by
    simp [insert_subset_iff,allChosen.1,allChosen.2.1,allChosen.2.2]
  obtain ⟨v,hv⟩ := h _ sub ⟨(i,false),mem_insert_self _ _⟩
  exact none v hv

theorem at_most_forty {T : Labels} (h : Full.Feasible T) : (added T).card ≤ 40 := by
  have left : ∃ i : Fin 57, (i = 15 ∨ i = 16 ∨ i = 55) ∧ i ∉ T := by
    rcases triangle99 h 15 16 55 (by decide) with a | b | c
    · exact ⟨15,by decide,a⟩
    · exact ⟨16,by decide,b⟩
    exact ⟨55,by decide,c⟩
  have right : ∃ j : Fin 57, (j = 17 ∨ j = 18 ∨ j = 56) ∧ j ∉ T := by
    rcases triangle99 h 17 18 56 (by decide) with a | b | c
    · exact ⟨17,by decide,a⟩
    · exact ⟨18,by decide,b⟩
    exact ⟨56,by decide,c⟩
  obtain ⟨i,li,mi⟩ := left
  obtain ⟨j,rj,mj⟩ := right
  have ii : i ∉ univ.map keep := by rcases li with rfl|rfl|rfl <;> decide
  have jj : j ∉ univ.map keep := by rcases rj with rfl|rfl|rfl <;> decide
  have ne : i ≠ j := by rcases li with rfl|rfl|rfl <;> rcases rj with rfl|rfl|rfl <;> decide
  have ni : i ∉ added T := fun mem => mi (mem_sdiff.mp mem).1
  have nj : j ∉ added T := fun mem => mj (mem_sdiff.mp mem).1
  have sub : insert i (insert j (added T)) ⊆ univ \ univ.map keep := by
    refine insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ii⟩,?_⟩
    refine insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,jj⟩,?_⟩
    exact fun _ hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have top := (card_le_card sub).trans (by decide : (univ \ univ.map keep).card ≤ 42)
  rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at top
  omega


private theorem small_endpoints :
    ∀ e : Place, e.1.val < 55 →
      (Full.edge e).1.val < 19 ∧
      (if e.1.val < 15 then (Full.edge e).2.val < 19
       else (Full.edge e).2.val + 11 = 2*e.1.val + e.2.toNat) := by
  intro e low
  by_cases inside : e.1.val < 15
  · let z := R.edge (⟨e.1.val,inside⟩,e.2)
    simp [Full,inside]
    exact ⟨z.1.isLt,z.2.isLt⟩
  simp [Full,inside,low]
  omega

private theorem leaf99 (e f : Place) (he : e.1 ∈ spokes) (hf : f.1.val < 55) :
    Full.endsAt f (Full.edge e).2 = if f = e then 1 else 0 := by
  obtain ⟨le,lt⟩ := (mem_filter.mp he).2
  have num := (small_endpoints e lt).2
  rw [ite_eq_right (not_lt.mpr le)] at num
  have big : 19 ≤ (Full.edge e).2.val := by omega
  obtain ⟨a,b⟩ := small_endpoints f hf
  have first : (Full.edge f).1 ≠ (Full.edge e).2 := by omega
  have last : (Full.edge f).2 = (Full.edge e).2 ↔ f = e := by
    refine ⟨?_,fun h => h ▸ rfl⟩
    intro eq
    split at b
    · omega
    have hf' : f.2.toNat ≤ 1 := (by decide : ∀ b : Bool, b.toNat ≤ 1) _
    have he' : e.2.toNat ≤ 1 := (by decide : ∀ b : Bool, b.toNat ≤ 1) _
    have hi : f.1 = e.1 := Fin.ext (by omega)
    have hb : f.2 = e.2 :=
      (by decide : ∀ a b : Bool, a.toNat = b.toNat → a = b) _ _ (by omega)
    exact Prod.ext hi hb
  simp only [endsAt,ite_eq_right first,last,zero_add]

theorem extend_forest {A : Selection} (h : R.Feasible A) : Full.Feasible (includeSpokes A) := by
  intro S sub ne
  by_cases haveLeaf : ∃ e ∈ S, e.1 ∈ spokes
  · obtain ⟨e,he,big⟩ := haveLeaf
    have small (f : Place) (hf : f ∈ S) : f.1.val < 55 := by
      rcases mem_union.mp (mem_positions.mp (sub hf)) with coreLabel | pad
      · obtain ⟨i,_,eq⟩ := mem_map.mp coreLabel
        rw [← eq]
        change i.val < 55
        omega
      exact (mem_filter.mp pad).2.2
    refine ⟨(Full.edge e).2,?_⟩
    rw [degree,sum_congr rfl (fun f hf => leaf99 e f big (small f hf))]
    simp [he]
  apply ((keep_ok A).mp h) S _ ne
  intro e he
  exact mem_positions.mpr ((mem_union.mp (mem_positions.mp (sub he))).resolve_right
    (fun hit => haveLeaf ⟨e,he,hit⟩))

private theorem core_include (A : Selection) : core (includeSpokes A) = A := by
  ext i
  have small : keep i ∉ spokes := by
    intro hi
    have high := (mem_filter.mp hi).2.1
    exact (Nat.not_le_of_lt i.isLt) high
  simp [mem_core,includeSpokes,small]

private theorem loss (U T : Labels) :
    (U \ T).card = (core U \ core T).card + (added U \ added T).card := by
  have one : core (U \ T) = core U \ core T := by
    ext i
    simp only [mem_core,mem_sdiff]
  have two : added (U \ T) = added U \ added T := by
    ext i
    simp only [added,mem_sdiff]
    tauto
  rw [core_count (U \ T),one,two]

theorem split_distance (U T : Labels) :
    length U T = changes (core U) (core T) + length (added U) (added T) := by
  unfold length changes
  rw [loss U T,loss T U]
  omega

private theorem added_include (A : Selection) : added (includeSpokes A) = spokes := by
  ext i
  rw [added,mem_sdiff,includeSpokes,mem_union]
  constructor
  · rintro ⟨u | w,b⟩
    · obtain ⟨j,_,rfl⟩ := mem_map.mp u
      exact False.elim (b (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
    exact w
  intro hw
  refine ⟨Or.inr hw,?_⟩
  intro bad
  obtain ⟨j,_,rfl⟩ := mem_map.mp bad
  exact (Nat.not_le_of_lt j.isLt) (mem_filter.mp hw).2.1

theorem include_size (A : Selection) : (includeSpokes A).card = A.card + 40 := by
  rw [core_count,core_include,added_include,show spokes.card = 40 by decide]

theorem include_distance (A B : Selection) :
    length (includeSpokes A) (includeSpokes B) = changes A B := by
  rw [split_distance,core_include,core_include,added_include,added_include]
  simp [length]

/-- Only the core can improve the size. Deleting or replacing any
of the forty spoke pairs costs extra symmetric difference. -/
theorem full_distance {T : Labels} (h : Full.Feasible T) :
    7*T.card + length spokes (added T) ≤
      7*46 + length (includeSpokes start) T := by
  have ok := core_forest h
  have cap := at_most_forty h
  have bound : 7*(core T).card ≤ 42 + changes start (core T) := by
    by_cases eight : 8 ≤ (core T).card
    · rw [forced ok eight]
      decide
    by_cases seven : 7 ≤ (core T).card
    · have := distance ok seven
      omega
    omega
  rw [split_distance (includeSpokes start) T,core_include,added_include,core_count T]
  omega

theorem tight_spokes {T : Labels} (h : Full.Feasible T)
    (tight : 7*T.card = 7*46 + length (includeSpokes start) T) : added T = spokes := by
  have := full_distance h
  unfold length at *
  have left : (spokes \ added T).card = 0 := by omega
  have right : (added T \ spokes).card = 0 := by omega
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp right))
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp left))

theorem max_core {T : Labels} (h : Full.Feasible T) (big : 48 ≤ T.card) :
    core T = win := by
  have cap := at_most_forty h
  have count := core_count T
  exact forced (core_forest h) (by omega)

theorem max_full : Full.Maximum (includeSpokes win) := by
  refine ⟨extend_forest last_forest,?_⟩
  intro T h
  have eight := optimal.2 _ (core_forest h)
  have cap := at_most_forty h
  rw [core_count T,include_size]
  omega

/-- In the connected input the first gain under consideration
closes the shell at height four. A further gain must use five
changes there. -/
theorem connected_case :
    let A := includeSpokes start
    let B := includeSpokes middle
    let C := includeSpokes win
    Full.Feasible A ∧ Full.Feasible B ∧ Full.Maximum C ∧
    A.card = 46 ∧ B.card = 47 ∧ C.card = 48 ∧
    length A B = 7 ∧ length B C = 7 ∧ length A C = 14 ∧
    height (core B) = 4 ∧
    (∀ T, Full.Feasible T → A.card < T.card → 7 ≤ length A T) ∧
    (∀ T, Full.Feasible T → B.card < T.card →
      height (core T) = 5 ∧ 7 ≤ length B T) := by
  dsimp only
  refine ⟨extend_forest first_forest,extend_forest during,max_full,
    by rw [include_size]; decide,by rw [include_size]; decide,by rw [include_size]; decide,
    by rw [include_distance]; decide,by rw [include_distance]; decide,
    by rw [include_distance]; decide,by rw [core_include]; decide,?_,?_⟩
  · intro T h more
    rw [include_size,show start.card = 6 by decide] at more
    have := full_distance h
    omega
  intro T h more
  rw [include_size,show middle.card = 7 by decide] at more
  have eq := max_core h (by omega)
  rw [split_distance,core_include,eq,show changes middle win = 7 by decide]
  exact ⟨by decide,Nat.le_add_right _ _⟩

#print axioms connected_case
#print axioms tight_spokes

#guard (Reduction.ArrayCode.compress (99,fullData)).1.2 == (99,fullData)
#guard (Greedy.run (99,fullData)).1 == GMP.mask (includeSpokes start)
#guard (Screen.front.eval (99,fullData)).1.2 == false

end GMP.Nineteen.Revisit
