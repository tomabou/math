import Rank2.Online.Stitch

/-! A merge sort with measured control work. The comparison does not use
any enumeration or choice of representatives. -/
set_option autoImplicit false
namespace Rank2.Online
open Address
variable {I : Type} [Address I]

def arrange : ℕ → List I → Run (List I)
  | 0, xs => .step xs 4
  | _+1, [] => .step [] 8
  | _+1, [i] => .step [i] 8
  | d+1, i::j::xs =>
    let s := bisect (i::j::xs) (i::j::xs)
    let u := arrange d s.val.1
    let v := arrange d s.val.2
    let m := stitch u.val v.val
    ⟨m.val,24+s.work+u.work+v.work+m.work,0⟩

def arrangeCost : ℕ → ℕ → ℕ
  | 0, _ => 4
  | d+1, n =>
    if n < 2 then 8 else
      24+(16*(n/2)+8)+arrangeCost d (n/2)+arrangeCost d (n-n/2)+(24*n+8)

structure Arranged (l : List I) (d h : ℕ) (r : Run (List I)) : Prop where
  perm : r.val.Perm l
  sorted : r.val.Pairwise before
  work : r.work ≤ allot h l.length
  exact_work : r.work = arrangeCost d l.length
  peak : r.peak=0

theorem arrange_ok (d h : ℕ) (l : List I)
    (hd : l.length < d) (hh : l.length ≤ 2^h) :
    Arranged l d h (arrange d l) := by
  induction d generalizing h l with
  | zero => omega
  | succ d ih =>
    match l with
    | [] => exact ⟨.refl _,.nil,le_rfl,by simp [arrangeCost,arrange,Run.step],rfl⟩
    | [i] =>
      refine ⟨.refl _,List.pairwise_singleton ..,?_,by simp [arrangeCost,arrange,Run.step],rfl⟩
      exact Nat.le_add_left _ _
    | i::j::xs =>
      have hn : 2 ≤ (i::j::xs).length := by simp
      cases h with
      | zero => rw [Nat.pow_zero] at hh;omega
      | succ h =>
        obtain ⟨e,hd₁,hd₂,hh₁,hh₂,_,hw,_⟩ := split_bounds (i::j::xs) hd hn hh
        have hl := ih h _ hd₁ hh₁
        have hr := ih h _ hd₂ hh₂
        rw [arrange]
        have hm := stitch_ok (arrange d (bisect (i::j::xs) (i::j::xs)).val.1).val
          (arrange d (bisect (i::j::xs) (i::j::xs)).val.2).val
        refine ⟨?_,stitch_sorted _ _ hl.sorted hr.sorted,?_,?_,rfl⟩
        · dsimp only
          rw [hm.1]
          exact (List.merge_perm_append _).trans
            ((hl.perm.append hr.perm).trans (List.Perm.of_eq e))
        · have ht := congrArg List.length e
          rw [List.length_append] at ht
          have ha := allot_sum e hn h
          have h₁ := hl.work
          have h₂ := hr.work
          dsimp only
          rw [hm.2.1,hl.perm.length_eq,hr.perm.length_eq]
          omega
        · obtain ⟨_,h₁,h₂,_⟩ := halves _ hn
          have ht := congrArg List.length e
          rw [List.length_append] at ht
          dsimp only
          rw [hm.2.1,hl.perm.length_eq,hr.perm.length_eq,ht,hl.exact_work,hr.exact_work,h₁,h₂,
            bisect_steps _ _ le_rfl,arrangeCost]
          simp only [not_lt.mpr hn,↓reduceIte]

def sortRun (l : List I) : Run (List I) :=
  let n := l.length
  let t := arrange (n+1) l
  ⟨t.val,t.work+16*n+16,t.peak⟩

theorem sortRun_ok (l : List I) :
    let r := sortRun l
    r.val.Perm l ∧ r.val.Pairwise before ∧
      r.work ≤ 256 * limit l.length * l.length + 24 ∧
      r.work = arrangeCost (l.length+1) l.length + 16*l.length+16 ∧ r.peak=0 := by
  have ha := arrange_ok _ _ l (Nat.lt_succ_self _) (covers _)
  refine ⟨ha.perm,ha.sorted,?_,?_,ha.peak⟩
  · exact (Nat.add_le_add_right (Nat.add_le_add_right ha.work _) _).trans
      (allot_outer l.length)
  exact congrArg (fun w => w+16*l.length+16) ha.exact_work

theorem sortRun_perm {l r : List I} (h : l.Perm r) : sortRun l = sortRun r := by
  obtain ⟨hl,sl,_,wl,pl⟩ := sortRun_ok l
  obtain ⟨hr,sr,_,wr,pr⟩ := sortRun_ok r
  have e := (hl.trans (h.trans hr.symm)).eq_of_pairwise' sl sr
  rw [h.length_eq] at wl
  exact (congrArg₂ (fun x w => Run.mk x w (sortRun l).peak) e (wl.trans wr.symm)).trans
    (congrArg (Run.mk _ _) (pl.trans pr.symm))

end Rank2.Online
