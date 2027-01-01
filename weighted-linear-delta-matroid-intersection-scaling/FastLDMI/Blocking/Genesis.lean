import FastLDMI.Blocking.Explode

/-! The first graph is exactly the list of centre contacts with m applied. -/

namespace FastLDMI.Blocking.Layers
open Sparse Forest Records LDMI
open Sparse.Step (fee)

variable {K : Type} [Field K] {n : ℕ} {R : Records (Fin n) K} {T : Cols n}
    {P : Steps (Fin n)} {o : Fin n} {h : ℕ} {i j : Fin n}

def central (R : Records (Fin n) K) (T : Cols n) (h : ℕ) (x : Fin n) :=
  if R.g x = (h:ℤ) then (T x).2 else []

def initial (R : Records (Fin n) K) (T : Cols n) (h : ℕ) : List (Arc (Fin n)) :=
  (every n).value.flatMap fun x => (central R T h x).map fun y => ((R.m x,R.m y),[])

theorem initial_mem (u : Listed R.A T) (e : Arc (Fin n)) :
    e ∈ initial R T h ↔
      ∃ i j, R.g i = (h:ℤ) ∧ Edge R.A i j ∧ ((R.m i,R.m j),[]) = e := by
  rw [initial,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,g⟩
    obtain ⟨j,w,rfl⟩ := List.mem_map.mp g
    unfold central at w
    split at w
    · rename_i c; exact ⟨i,j,c,((u.mem _ _).mp w).2,rfl⟩
    contradiction
  rintro ⟨i,j,b,g,rfl⟩
  refine ⟨i,every_mem n _,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  rw [central,if_pos b]
  exact (u.mem _ _).mpr ⟨trivial,g⟩

theorem initial_valid (a : Plane R o h) (u : Listed R.A T) {e : Arc (Fin n)}
    (he : e ∈ initial R T h) : GoldArc R ((h:ℤ)+1) e := by
  obtain ⟨i,j,b,g,rfl⟩ := (initial_mem u _).mp he
  have := a.even
  have := a.low
  have := R.contact g
  have pi := a.in_record g (by omega)
  have pj := a.in_record (R.alt.flip g) (by omega)
  have := R.record pi
  have := R.record pj
  refine ⟨gold_even (x := R.m i) (y := R.m j) (t := (h:ℤ)+1) (R.paired.mem pi) (R.paired.mem pj)
    (by omega) (by omega) (by omega) ?_,?_⟩
  · rw [a.invol,a.invol]
    exact g
  change (2:ℤ) = 2*((h:ℤ)+1)-R.D
  omega

theorem initial_graph (a : Plane R o h) (u : Listed R.A T) :
    arcs (initial R T h) = R.Adj ((h:ℤ)+1) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨⟨⟨i,j⟩,L⟩,e,z⟩
    have w : R.Adj ((h:ℤ)+1) i j := (initial_valid a u e).edge
    simp only [Prod.mk.injEq] at z
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact w
    exact w.reverse
  intro e
  obtain ⟨hx,gx⟩ := e.mem
  obtain ⟨hy,gy⟩ := e.reverse.mem
  have := a.even
  have := R.record hx
  have z := (adj_even hx hy gx gy (by omega)).mp e
  exact ⟨((x,y),[]),(initial_mem u _).mpr ⟨_,_,by omega,z,by rw [a.invol,a.invol]⟩,.inl rfl⟩

abbrev Fresh (n : ℕ) := Cols n × (Fin n → Fin n) × (Fin n → ℤ) × ℕ

variable (K) [DecidableEq K]

def centreCode : Step K n (Fresh n × Fin n) (List (Fin n)) :=
  open Sparse.Step in
  let v := fst.right.right
  ((v.left.get snd).equals v.right.index).cases (fst.left.get snd).right nil

def arcCode : Step K n ((Fresh n × Fin n) × Fin n) (Arc (Fin n)) :=
  open Sparse.Step in
  let m := fst.left.right.left
  ((m.get fst.right).pair (m.get snd)).pair nil

theorem centreValue (A : Fresh n) (i : Fin n) :
    (centreCode K).val (A,i) =
      if A.2.2.1 i = (A.2.2.2:ℤ) then (A.1 i).2 else [] := by
  simp only [centreCode,Step.cases,Step.equals_val,Step.get,Step.index,Step.left,Step.right,
    Step.via,Step.pair,Step.fst,Step.snd,Step.atom,decide_eq_true_eq]
  rfl

theorem arcValue (A : Fresh n) (i j : Fin n) :
    (arcCode K).val ((A,i),j) = ((A.2.1 i,A.2.1 j),[]) := rfl

theorem freshSize :
    (centreCode K (n := n)).size+2 ≤ 256 ∧ (arcCode K (n := n)).size+16 ≤ 256 := by
  simp only [centreCode,arcCode,Step.cases,Step.equals,Step.both,Step.before,Step.get,Step.index,
    Step.nil,Step.left,Step.right,Step.via,Step.pair,Step.fst,Step.snd,Step.atom,Step.size,Core.size]
  decide

def genesis (T : Cols n) (m : Fin n → Fin n) (g : Fin n → ℤ) (h : ℕ) (a : Fin n → Bool) :=
  let L := every n
  let w := explode (centreCode K) (arcCode K) (T,m,g,h) L.value
  let s := thinRun K a w.value
  (⟨s.value,1+L.cost+4+2+w.cost+2+s.cost+1⟩ : MM.Result (List (Arc (Fin n))))

variable {K}

theorem genesis_spec (a : Plane R o h) (u : Listed R.A T) (P : Steps (Fin n)) :
    let r := genesis K T R.m R.g h (active R.m P)
    Net R P ((h:ℤ)+1) r.value ∧ r.cost ≤ 1500*(1+n+mass T)*fee n := by
  let A : Fresh n := (T,R.m,R.g,h)
  let w := explode (centreCode K) (arcCode K) A (every n).value
  obtain ⟨v,l,c⟩ := explode_spec (centreCode K) (arcCode K) A (every n).value
  obtain ⟨sub,hc,d,b⟩ := thinRun_spec K (active R.m P) w.value
  have e : w.value = initial R T h := by
    simp only [w,v,centreValue,arcValue]
    rfl
  have ee : arcs w.value = R.Adj ((h:ℤ)+1) := e.symm ▸ initial_graph a u
  rw [ee] at hc
  refine ⟨⟨fun _ he => initial_valid a u (e ▸ sub.subset he),hc,d⟩,?_⟩
  let N := tally (every n).value fun x => ((centreCode K).val (A,x)).length
  have t : N ≤ mass T := by
    unfold N
    rw [every_tally]
    apply Finset.sum_le_sum
    intro i _
    rw [centreValue]
    split
    · exact (u.length i).symm.le
    exact Nat.zero_le _
  have len : w.value.length ≤ mass T := l.le.trans t
  replace b := b.trans (show _ ≤ 1200*(1+mass T)*fee n from by gcongr)
  rw [every_length] at c
  obtain ⟨x,y⟩ := freshSize K (n := n)
  replace c := c.trans (show _ ≤ (1+256*n+256*mass T)*fee n from by gcongr)
  have i := every_bound n
  have := fee_ge n
  simp only [genesis,w,A,mul_add,add_mul,mul_assoc,mul_one,one_mul] at i b c ⊢
  omega

end FastLDMI.Blocking.Layers
