import FastLDMI.Blocking.Settle

/-! Build the final local table using all terminals as sources. -/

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
variable {tt : Axis T} {m : ℕ} {s₀ : LocalTable T I R K m}

def Everywhere (axis : Axis (V T I R)) :=
  let r := fill axis false (fun _ => ⟨true,1⟩)
  (⟨bits r.value,3+r.cost⟩ : Result (Finset (V T I R)))

omit [Field K] [DecidableEq K] in
theorem everywhere_spec (axis : Axis (V T I R)) :
    (Everywhere axis).value = univ ∧ (Everywhere axis).cost ≤ 11+8*axis.len := by
  obtain ⟨y,z⟩ := fill_spec (n:=1) axis false (fun _ => ⟨true,1⟩) (fun _ => true)
    (fun _ => rfl) (fun _ => le_rfl)
  simp only [Everywhere,y]
  exact ⟨by ext; simp,by omega⟩

def rootTable (axis : Axis (V T I R)) (tt : Axis T) (e : V T I R ≃ Fin w)
    (j₀ : R) (F : Frozen T I R K) (d : ℕ) (price : V T I R → ℤ)
    (s : Roster T I R K) :=
  let H := Everywhere axis
  let b := blockList axis F.used H.value s.watch
  let p := Seq.maps (fun i => ⟨root (I:=I) (R:=R) i,2⟩) tt.indices
  let v := build axis e p.value b.value.2 F.A (2*(d:ℤ)) 0 price (tip j₀)
    b.value.1 s.maxSize s.packet
  (⟨v.value,1+H.cost+2+4+b.cost+1+1+p.cost+2+1+2+1+6+1+2+12+v.cost⟩ :
    Result (Σ m, LocalTable T I R K m))

def Top (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (j₀ : R) (s : LocalTable T I R K m) :=
  ∃ P u B q, Focus M F d P univ ∧ Truth M F d P u ∧ Ready F d P u B ∧
    Filled F d P univ B 0 (tip j₀) q s

omit [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem terms_le (tt : Axis T) (e : V T I R ≃ Fin w) : tt.len ≤ w := by
  rw [tt.length_eq,← e_size e]
  exact Fintype.card_le_of_injective (root (I:=I) (R:=R)) Sum.inl_injective

omit [Field K] [DecidableEq K] in
theorem full_spent (P : Finset (Finset (V T I R))) (e : V T I R ≃ Fin w) :
    spent P univ (dais (univ : Finset (V T I R)) univ).card ≤ 2*(w+1)^2 := by
  have i := increase_top P univ
  have s := card_le_univ (dais (univ : Finset (V T I R)) univ)
  rw [e_size e] at i s
  rw [spent,card_univ,e_size e]
  nlinarith

private theorem charge {n b p r v x g w : ℕ}
    (a : n ≤ 11+8*w) (c : b ≤ 24+32*w) (t : p ≤ 3+(9+2)*r) (h : r ≤ w)
    (y : v ≤ 62000*x*g) (s : x ≤ 2*(w+1)^2) (q : g ≤ tariff w) :
    1+n+2+4+b+1+1+p+2+1+2+1+6+1+2+12+v ≤ 125000*(w+1)^2*tariff w := by
  replace y := y.trans (show _ ≤ 62000*(2*(w+1)^2)*tariff w from by gcongr)
  have := Nat.mul_le_mul_left ((w+1)^2) (tariff_ge w)
  nlinarith

theorem rootTable_spec (axis : Axis (V T I R)) (tt : Axis T) (e : V T I R ≃ Fin w)
    (j₀ : R) (f : Focus M F d P univ) (r : Correct M F d P state) :
    let y := rootTable axis tt e j₀ F d (base F d) state
    Top M F d j₀ y.value.2 ∧ y.cost ≤ 125000*(w+1)^2*tariff w := by
  obtain ⟨u,B,rfl,t,r⟩ := r
  obtain ⟨h,c⟩ := everywhere_spec axis
  let b := blockList axis F.used univ (watching P)
  obtain ⟨s,a,l,p⟩ := block_spec axis F univ P
  obtain ⟨v,z⟩ := Seq.maps_le (T:=2) (fun i => ⟨root (I:=I) (R:=R) i,2⟩)
    tt.indices root (fun _ => rfl) (fun _ => le_rfl)
  have y : Listed F P univ (tt.indices.map root) b.value.2 := by
    refine ⟨?_,a,tt.nodup.map Sum.inl_injective,l⟩
    intro i; simp [root_dais,tt.contains]
  obtain ⟨⟨q,W⟩,k⟩ := prepare y f t r 0 (tip j₀) axis e
  rw [axis.length_eq,e_size e] at c p
  have cost := charge c p z (terms_le tt e) k (full_spent P e) (W.fee_le e)
  have top : Top M F d j₀
      (newInstance axis e (tt.indices.map root) b.value.2 F d P univ B 0 (tip j₀)).value.2 :=
    ⟨P,u,B,q,f,t,r,W⟩
  unfold newInstance at top cost
  rw [root_time f.valid] at top cost
  dsimp only [rootTable,roster]
  rw [h,v,s]
  exact ⟨top,cost⟩

end
end FastLDMI.Blocking.Regions
