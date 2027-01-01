import FastLDMI.Blocking.DoShell

/-! Amortized charge of the complete postorder. Cross-packet work
is paid for only once per ordered pair of physical coordinates. -/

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

def process (c : Config T I R K w) :
    Roster T I R K → List (Stamp (V T I R)) → Result (Roster T I R K)
  | s,[] => ⟨s,2+1⟩
  | s,z::Z =>
    let p := doShell c s z
    let r := process c p.value Z
    ⟨r.value,2+2+3+p.cost+3+r.cost⟩

def debt (w d : ℕ) (L : List (Finset (V T I R))) :=
  (10+200*(w+1))*L.length+2500000*((d+1)*((L.map card).sum+L.length))*tariff w

def paid (w : ℕ) (P : Finset (Finset (V T I R))) :=
  2500000*(covered P).card*tariff w

private theorem combine {i a h k d m l q b w r : ℕ}
    (x : a ≤ 200*(w+1)+2500000*((d+1)*(h+1)+i)*r)
    (y : b+2500000*(k+i)*r ≤ 3+((10+200*(w+1))*m+
      2500000*((d+1)*(l+m))*r)+2500000*q*r) :
    2+2+3+a+3+b+2500000*k*r ≤
      3+((10+200*(w+1))*(m+1)+2500000*((d+1)*((h+l)+(m+1)))*r)+2500000*q*r := by
  simp only [add_mul,mul_add,one_mul,mul_one,mul_assoc] at x y ⊢
  omega

theorem process_spec (axis : Axis (V T I R)) (rr : Axis R) (e : V T I R ≃ Fin w) (j₀ : R)
    (q : Pending M F d P (Z.map Stamp.cut)) (s : Correct M F d P state) :
    let v := process (canonical axis rr e j₀ F d) state Z
    ∃ Q, Focus M F d Q univ ∧ Correct M F d Q v.value ∧
      v.cost+paid w P ≤ 3+debt w d (Z.map Stamp.cut)+paid w Q := by
  induction Z generalizing P state with
  | nil =>
    refine ⟨P,q.top,s,?_⟩
    simp [debt,process]
  | cons z Z ih =>
    obtain ⟨h,f,t⟩ := q.next
    obtain ⟨a,c⟩ := doShell_spec axis rr e j₀ f h s
    obtain ⟨Q,l,y,b⟩ := ih t a
    refine ⟨Q,l,y,?_⟩
    simp only [process,List.map_cons,debt,paid,List.length_cons,List.sum_cons]
    simp only [debt,paid,covered_step] at b
    exact combine c b

omit [Field K] [DecidableEq K] in
theorem paid_le (e : V T I R ≃ Fin w) (P : Finset (Finset (V T I R))) :
    paid w P ≤ 2500000*(w^2)*tariff w := by
  have t := card_le_univ (covered P)
  rw [Fintype.card_prod,e_size e,← pow_two] at t
  unfold paid; gcongr

private theorem debt_le {m n w l d r a : ℕ} (p : m ≤ w) (q : n ≤ w*d)
    (e : l ≤ 2500000*w^2*r) (h : 64 ≤ r)
    (u : a ≤ 3+((10+200*(w+1))*m+2500000*((d+1)*(n+m))*r)+l) :
    a ≤ 3000000*((w+1)^2+(d+1)^2*w)*r := by
  have y : (d+1)*(n+m) ≤ (d+1)^2*w := by nlinarith
  replace u := u.trans (show _ ≤ 3+((10+200*(w+1))*w+2500000*((d+1)^2*w)*r)+
    2500000*w^2*r from by gcongr)
  have := Nat.mul_le_mul_left ((w+1)^2) h
  nlinarith

theorem process_all (axis : Axis (V T I R)) (rr : Axis R) (e : V T I R ≃ Fin w) (j₀ : R)
    (v : F.Valid M d) (g : F.Grades d) (h : Z.map Stamp.cut = queue F) :
    let y := process (canonical axis rr e j₀ F d) (roster d ∅ (fun _ => [])) Z
    (∃ Q, Focus M F d Q univ ∧ Correct M F d Q y.value) ∧
    y.cost ≤ 3000000*((w+1)^2+(d+1)^2*w)*tariff w := by
  have q : Pending M F d ∅ (Z.map Stamp.cut) := h.symm ▸ Pending.all v g
  obtain ⟨Q,l,b,c⟩ := process_spec axis rr e j₀ q
    ⟨_,_,rfl,Truth.first v g,Ready.start F d⟩
  have x := q.limit
  have y := q.depth_sum
  rw [e_size e] at x y
  exact ⟨⟨Q,l,b⟩,debt_le x y (paid_le e Q) (tariff_ge w) ((Nat.le_add_right _ _).trans c)⟩

end
end FastLDMI.Blocking.Regions
