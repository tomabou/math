import GeneralMatching.Directed.Model

/-! 各行の和、元の頂点の保存則、および両方向の実行可能性。 -/
namespace GM.Directed
open WM WM.Root WM.BinaryNear
open WM.Flow (Changes effect)
open FlowLP (cost grad Balanced)
open Finset
noncomputable section

variable {q L : ℕ} {d : Changes} {l : Arcs} {e : Arc} {x : Arc → ℕ} {y : Item → ℕ}

abbrev Feas (q : ℕ) (d : Changes) (l : Arcs) := Trans.Bal (q^2) (changes q d l) (rows l)

def Full (q : ℕ) (l : Arcs) (y : Item → ℕ) :=
  ∀ i ∈ l, y (spare i) + y (used i) = q^2

theorem row_sum (h : Shape q l) (hq : 0 < q) (hy : Feas q d l y) : Full q l y := by
  intro i hi
  let z := Leaves.point (Direct.left (number i))
  have right (u) : z (Direct.right u) = 0 := if_neg (Leaves.separate _ _).symm
  have hit : z (Direct.left (number i)) = 1 := if_pos rfl
  have miss (j : Arc) (hj : j ∈ l.toFinset) (ne : j ≠ i) :
      z (Direct.left (number j)) = 0 := by
    apply if_neg
    intro eq
    unfold Direct.left at eq
    exact ne (List.inj_on_of_nodup_map h.numbered (List.mem_toFinset.mp hj) hi (by omega))
  have h0 : effect (z ∘ Direct.right) d = 0 := by
    simp [effect,right]
  have gaps (j : Arc) : gap z (spare j) = z (Direct.left (number j)) := by
    change z (Direct.left (number j)) - z (Direct.right (src j)) = _
    rw [right,sub_zero]
  have gapu (j : Arc) : gap z (used j) = z (Direct.left (number j)) := by
    change z (Direct.left (number j)) - z (Direct.right (dst j)) = _
    rw [right,sub_zero]
  have eq : cost (rows l).toFinset y (gap z) = Trans.rhs (q^2) (changes q d l) z := hy z
  rw [cost,h.sum_rows,h.total hq,h0,add_zero] at eq
  have sing (f : Arc → ℝ) :
      ∑ j ∈ l.toFinset, f j*z (Direct.left (number j)) = f i := by
    rw [sum_eq_single_of_mem i (List.mem_toFinset.mpr hi)
      (fun j hj ne => by rw [miss j hj ne,mul_zero]),hit,mul_one]
  have one : ∑ j ∈ l.toFinset, z (Direct.left (number j)) = 1 := by
    simpa using sing (fun _ => 1)
  simp only [gaps,gapu,sum_add_distrib,sing,one,mul_one,unit_eq] at eq
  exact_mod_cast eq

theorem Full.split (hy : Full q l y) (h : Shape q l) (z : ℕ → ℝ) :
    cost (rows l).toFinset y (gap z) = unit q * ∑ i ∈ l.toFinset, gap z (spare i) +
      cost l.toFinset (pull y) (grad src dst (z ∘ Direct.right)) := by
  rw [cost,h.sum_rows,cost,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have eq : unit q = (y (spare i):ℝ) + y (used i) := by
    rw [unit_eq,← hy i (List.mem_toFinset.mp hi),Nat.cast_add]
  rw [eq]
  change (y (spare i):ℝ) * (z (Direct.left (number i))-z (Direct.right (src i))) +
    (y (used i):ℝ)*(z (Direct.left (number i))-z (Direct.right (dst i))) =
    ((y (spare i):ℝ)+y (used i))*(z (Direct.left (number i))-z (Direct.right (src i))) +
      (y (used i):ℝ)*(z (Direct.right (src i))-z (Direct.right (dst i)))
  ring

theorem encode_bal (h : Shape q l) (hq : 0 < q) (full : Full q l y) (hx : Bal d l (pull y)) :
    Feas q d l y := by
  intro z
  change cost (rows l).toFinset y (gap z) = _
  rw [full.split h, h.total hq,hx]
  rfl

theorem decode_bal (h : Shape q l) (hq : 0 < q) (hy : Feas q d l y) : Bal d l (pull y) := by
  intro p
  let z := Direct.merge (p,p)
  have eq : z ∘ Direct.right = p := congrArg Prod.snd (Direct.split_merge (p,p))
  have hz : cost (rows l).toFinset y (gap z) = Trans.rhs (q^2) (changes q d l) z := hy z
  rw [(row_sum h hq hy).split h,h.total hq,eq] at hz
  exact add_left_cancel hz

theorem push (h : Shape q l) (hq : 0 < q) (hx : Bal d l x) (bound : ∀ i ∈ l.toFinset, x i ≤ q^2) :
    ∃ y, Feas q d l y ∧ ∀ i ∈ l, pull y i = x i := by
  let fromRow (j : Item) := Function.invFunOn number (l.toFinset : Set Arc) (src j)
  have inv (i : Arc) (hi : i ∈ l) :
      Function.invFunOn number (l.toFinset : Set Arc) (number i) = i := by
    have inj : Set.InjOn number (l.toFinset : Set Arc) :=
      fun _ ha _ hb => List.inj_on_of_nodup_map h.numbered
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    exact inj.leftInvOn_invFunOn (List.mem_toFinset.mpr hi)
  let y (j : Item) := if number j = 2*src j then q^2 - x (fromRow j) else x (fromRow j)
  have good (i : Arc) (hi : i ∈ l) : pull y i = x i := by
    change (if 2*number i+1 = 2*number i then _ else x (fromRow (used i))) = _
    rw [if_neg (by omega)]
    exact congrArg x (inv i hi)
  refine ⟨y,encode_bal h hq ?_ ?_,good⟩
  · intro i hi
    have eq : y (spare i) = q^2 - x i := by
      change (if 2*number i = 2*number i then q^2-x (fromRow (spare i)) else _) = _
      rw [if_pos rfl,show fromRow (spare i) = i from inv i hi]
    change y (spare i) + pull y i = _
    rw [eq,good i hi,Nat.sub_add_cancel (bound i (List.mem_toFinset.mpr hi))]
  · intro z
    rw [← hx z]
    exact sum_congr rfl fun i hi => by rw [good i (List.mem_toFinset.mp hi)]

theorem Ready.data (h : Ready q d l) (big : 4*q ≤ 2^L) (large : 1 ≤ L) :
    Trans.Data L q (q^2) (changes q d l) (rows l) := by
  have small : q ≤ 2^L := by omega
  have width : 2*q ≤ 2^(Chain.n L) := by
    apply le_trans (Nat.mul_le_mul_left 2 small)
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold Chain.n; omega)
  refine ⟨h.row_ids,h.ends,h.simple,?_,pow_pos h.pos _,Nat.pow_le_pow_left small _,?_,?_,?_,?_⟩
  · rw [rows_length]; have := h.count; omega
  · intro i hi
    rcases List.mem_append.mp hi with hs|hs
    · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hs
      have bd := h.bounds _ hj
      rcases List.mem_cons.mp hm with rfl|hm
      · change 2*number j < _
        omega
      · have eq := List.mem_singleton.mp hm
        subst i
        change 2*src j+1 < _
        omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
      have := h.vertices j hj
      change 2*j.1+1 < _
      omega
  · rw [changes_length]; have := h.count; have := h.size; omega
  · obtain ⟨a,ha⟩ := h.feasible
    obtain ⟨_,_,prices⟩ := h.prices
    obtain ⟨x,hx,cap,_⟩ := FlowLP.truncate ha h.cap prices
    obtain ⟨y,hy,_⟩ := push h.toShape h.pos hx cap
    exact ⟨y,hy⟩
  · intro y hy i hi
    obtain ⟨j,hj,eq⟩ := mem_rows.mp hi
    have := row_sum h.toShape h.pos hy j hj
    rcases eq with rfl|rfl <;> omega

end
end GM.Directed
