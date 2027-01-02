import NR15.Scan.Index

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X Y : Type}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}
variable {c : X → Issue F} {a' : X → Info} {j' : X → ℕ}
  {d : X → Front.Data F} {w : X → Mem ℕ}

theorem fix_exists (a : Fixed F c) (d : Fixed F a') :
    Fixed F (fun k => existsHit (unpack (c k)) (a' k)) :=
  (d.fst.lt (size_cost a.snd)).both (fix_hit a d.fst)

theorem fix_choose (a : Fixed F c) (d : Fixed F a') :
    Fixed F (fun k => choose (unpack (c k)) (a' k)) :=
  (fix_exists a d).branch (.by_test
    ((fix_old a d.fst).fst.snd.fst.lt (fix_old a a.snd.snd.snd).fst.snd.fst)
    d.fst a.snd.snd.snd) a.snd.snd.snd

theorem fix_member (a : Fixed F c) (d : Fixed F a') (h : Fixed F j') :
    Fixed F (fun k => Front.member (unpack (c k)) (a' k) (j' k)) := by
  have q := (fix_old a h).fst.fst
  exact (fix_exists a d).both ((q.eq (fix_old a a.snd.snd.snd).fst.fst).either
    ((d.snd.fst.get q).eq (.num 0)).neg)

theorem fix_paint (a : Fixed F c) (d : Fixed F a') (h : Fixed F j') :
    Fixed F (fun k => recolor (unpack (c k)) (a' k) (j' k)) := by
  have v := fix_old a (fix_choose a d)
  have u := (fix_member a d h).branch
    ((v.fst.fst.pair (v.fst.snd.fst.pair (.bit true))).pair v.snd) (fix_old a h)
  exact light_cost a.snd.fst.fst d.snd.snd a.snd.snd.fst (fix_origin a)
    (a.snd.fst.fst.snd.fst.get h) u

theorem fix_link (a : Fixed F c) (d : Fixed F a') (h : Fixed F j') :
    Fixed F (fun k => moveLink (unpack (c k)) (a' k) (j' k)) :=
  (fix_member a d h).branch (a.snd.snd.snd.inc (.num 1))
    (a.snd.fst.snd.snd.fst.get (fix_rep a.snd.fst.fst a.fst h))

theorem fix_priority (a : Fixed F c) (h : Fixed F j') :
    Fixed F (fun k => priority (unpack (c k)) (j' k)) :=
  (Fixed.int 0).minus (fix_old a h).fst.snd.fst.asInt


end NR15.Scan
