import FastLDMI.Blocking.OwnerRun

/-! Complete postorder transition. All execution data are dense
scalar tables or explicitly traversed lists. The message family,
processed family and future correctness witnesses are proof-only. -/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


open MM Emit

variable {w : ℕ} {axis : Axis (V T I R)} {L : List (Marked (V T I R))}
    {z : Stamp (V T I R)}

variable {B : Stock T I R K} {u : Family T I R K} {rr : Axis R} {j₀ : R}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

variable [DecidableEq K] {e : V T I R ≃ Fin w}
    {state : Roster T I R K} {Z : List (Stamp (V T I R))}

structure Config (T I R K : Type) (w : ℕ) where
  axis : Axis (V T I R)
  reserve : Axis R
  code : V T I R ≃ Fin w
  anchor : R
  mat : Mat (V T I R) K
  used : Finset R
  list : List (Marked (V T I R))
  price : V T I R → ℤ
  target : ℕ

def canonical (axis : Axis (V T I R)) (rr : Axis R) (e : V T I R ≃ Fin w)
    (j₀ : R) (F : Frozen T I R K) (d : ℕ) : Config T I R K w :=
  ⟨axis,rr,e,j₀,F.A,F.used,F.cuts.map tagged,base F d,d⟩

def Correct (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (state : Roster T I R K) : Prop :=
  ∃ u B, state = roster d P B ∧ Truth M F d P u ∧ Ready F d P u B

def doShell (c : Config T I R K w) (s : Roster T I R K) (z : Stamp (V T I R)) :=
  let j := owner c.reserve c.anchor z.cut
  let x := tip (T:=T) (I:=I) j.value
  let time := localTime c.target c.list z x
  let h := c.price x
  let b := blockList c.axis c.used z.cut s.watch
  let y := proper c.axis c.code [x] b.value.2 c.mat time.value h c.price x
    b.value.1 s.maxSize s.packet
  let p := transfer c.axis s z.cut x y.value
  (⟨p.value,3+3+j.cost+6+2+4+time.cost+2+4+4+b.cost+4+8+12+y.cost+2+5+p.cost⟩ :
    Result (Roster T I R K))

omit [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem reserve_le (rr : Axis R) (e : V T I R ≃ Fin w) : rr.len ≤ w := by
  rw [rr.length_eq,← e_size e]
  exact Fintype.card_le_of_injective (tip (T:=T) (I:=I)) (by intro i j; simp [tip])

private theorem charge {j t b y p w r l n a g : ℕ}
    (jr : j ≤ 11+26*r) (tr : t ≤ 9+18*l) (br : b ≤ 24+32*w)
    (yr : y ≤ 2500000*a*g) (pr : p ≤ 26+26*w+9*n)
    (r₀ : r ≤ w) (l₀ : l ≤ w) (n₀ : n ≤ w) :
    3+3+j+6+2+4+t+2+4+4+b+4+8+12+y+2+5+p ≤
      200*(w+1)+2500000*a*g := by omega

set_option maxRecDepth 5500 in
theorem doShell_spec (axis : Axis (V T I R)) (rr : Axis R) (e : V T I R ≃ Fin w) (j₀ : R)
    (f : Focus M F d P z.cut) (h : ExistsCut F z.cut) (s : Correct M F d P state) :
    let v := doShell (canonical axis rr e j₀ F d) state z
    Correct M F d (insert z.cut P) v.value ∧
    v.cost ≤ 200*(w+1)+2500000*amount d P z.cut*tariff w := by
  obtain ⟨u,B,rfl,t,r⟩ := s
  let j := (owner rr j₀ z.cut).value
  let x : V T I R := tip j
  obtain ⟨split,jc⟩ := owner_spec rr j₀ h f.valid.dual.proper
  obtain ⟨a,time⟩ := localTime_spec f split.1
  let b := blockList axis F.used z.cut (watching P)
  obtain ⟨v,i,l,k⟩ := block_spec axis F z.cut P
  have listed : Listed F P z.cut [x] b.value.2 := by
    refine ⟨?_,i,by simp,l⟩
    intro q; simp [split_dais f h split,x,j]
  let y := proper axis e [x] b.value.2 F.A (F.atCut d z.cut) (F.level d x)
    (base F d) x (blocks F P z.cut) (width d B) (packets d B)
  obtain ⟨o,yc⟩ := proper_spec axis e f t r h split listed x
  have n : y.value.length ≤ w :=
    o.bound.trans ((card_le_univ _).trans (e_size e).le)
  obtain ⟨q,pc⟩ := transfer_spec axis d B j y.value P z.cut
  have l₀ := cut_limit f.valid f.grade
  rw [axis.length_eq,e_size e] at k pc
  rw [e_size e] at l₀
  have budget := charge jc time k yc pc (reserve_le rr e) l₀ n
  have answer : Correct M F d (insert z.cut P) (transfer axis (roster d P B) z.cut x y.value).value :=
    ⟨_,_,q,t.advance f h split,r.advance f h split o⟩
  simp only [doShell,canonical,roster,a,base_tip,v]
  exact ⟨answer,budget⟩

end
end FastLDMI.Blocking.Regions
