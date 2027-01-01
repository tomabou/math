import WLMI.Distances.ThreeMove

/-! # The crossing search satisfies any inductively preserved contract -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Three
open Function Near Conga LV
variable {K : Type} [Field K] {n d h k l N b : ℕ} {i j : Fin n} {s t : Key}
variable {m : Net K n d} {D : Dists n} {B : Bank K n d k}
open Model Model.Build
variable [DecidableEq K] (J : Kit K n d N h l) (P : Inserter J k (k+1))
variable (A : Book K n h) {I : Dists n → Prop} {Q : Result n → Prop}

theorem advance (g : Live m D B) (hi : I D) (R : Laws m I Q) :
    match choose m (best J.T k (k+1) B) with
    | .inl (j,s) => D j = none ∧ I (settle D j s)
    | .inr q => Q (D,q) := by
  cases he : best J.T k (k+1) B with
  | none =>
    apply R.empty hi
    intro i s hs
    obtain ⟨u,hu,_⟩ := g.le J.T hs
    rw [he] at hu; contradiction
  | some u =>
    have ha := g.first J.T he
    simp only [choose,act]
    cases hq : m.2.2.2 (parent u.2.2) with
    | true => exact R.halt hi ha hq
    | false => exact ⟨ha.1.fresh,R.next hi ha hq⟩

theorem walk (g : Live m D B) (hi : I D) (R : Laws m I Q) (ht : remain D < b) :
    Likely (fun w : Bits N l =>
      let out := loopRun (fun z => (step J P A).run ((m,w),z)) b (state J A m D B w)
      (∃ y, out.1 = Option.some y ∧ Q y) ∧
      out.2 ≤ 1+finalFee n h+b*fee d h l k+credit d h l k B)
      (b*trioRisk n N) := by
  induction b generalizing D B with
  | zero => omega
  | succ b ih =>
    have hw := advance J g hi R
    cases he : choose m (best J.T k (k+1) B) with
    | inr q =>
      rw [he] at hw
      apply certain
      intro w
      obtain ⟨ha,hb⟩ := stop J P A m w he D
      dsimp only
      rw [loopRun,ha]
      refine ⟨⟨_,rfl,hw⟩,?_⟩
      dsimp only [addCost]; rw [Nat.succ_mul b (fee d h l k)]; omega
    | inl u =>
      rcases u with ⟨j,t⟩
      rw [he] at hw
      obtain ⟨hj,hi'⟩ := hw
      have hl := less hj t
      have ha := go J P A m he D
      have hb := ih (g.next hj t) hi' (by omega)
      rw [Nat.succ_mul b (trioRisk n N),Nat.add_comm (b*trioRisk n N)]
      apply (ha.and hb).map
      rintro w ⟨⟨hw,ht⟩,⟨hw',ht'⟩⟩
      dsimp only; rw [loopRun,hw]
      refine ⟨hw',?_⟩
      dsimp only [addCost]; rw [Nat.succ_mul b (fee d h l k)]; omega

def loadFee (n h : ℕ) := 1+n*5+100*(h+1)*n
def loadCode : Build K (fun _ : Raw K n d N l => A.load (blank n)) (loadFee n h) :=
  (table (atom .nil)).seq A.make

def search : Cmd K (Raw K n d N l) (Option (Result n)) :=
  .repeatUntil (n+1) (.pair (loadCode (K := K) (d := d) (N := N) (l := l) A).program
    (build J P)) (step J P A)

def bill (n d h l k : ℕ) :=
  10+loadFee n h+beginFee d n k h l+finalFee n h+(n+1)*fee d h l k
def risk (n N : ℕ) := n*danger (n+n+n) N+(n+1)*trioRisk n N

theorem search_ok (hk : 4*n < 2^k) (R : Laws m I Q) :
    Likely (fun w : Bits N l =>
      let out := (search J P A).run (m,w)
      (∃ y, out.1 = Option.some y ∧ Q y) ∧ out.2 ≤ bill n d h l k) (risk n N) := by
  have ht : remain (blank n) < n+1 := by simp [remain,blank]
  have ha := build_ok J P m
  have hb := walk J P A (start m hk) R.initial R ht
  apply (ha.and hb).map
  rintro w ⟨⟨he,ht⟩,⟨he',ht'⟩⟩
  obtain ⟨h₃,h₄⟩ := (loadCode A).spec (m,w)
  simp only [search,Cmd.run,addCost,he,h₃]
  have h₁ : mask (blank n) = openSet (n+n+n) := rfl
  simp only [state,h₁] at he' ht'
  refine ⟨he',?_⟩
  unfold bill
  have aux (a b c t u v w j : ℕ) (ha : a ≤ u) (hb : b+t ≤ v)
      (hc : c ≤ 1+w+j+t) : a+b+1+1+c ≤ 10+u+v+w+j := by omega
  exact aux _ _ _ _ _ _ _ _ h₄ ht ht'

theorem charge :
    bill n d h l k ≤ 5000000*(n+1)*(d+1)*Half.logs h l k := by
  unfold bill loadFee beginFee spawnFee perRow finalFee fee readFee updateFee trioFee
    rate base levelFee unitFee Half.logs
  ring_nf; omega

end WLMI.Three
