import FastLDMI.Blocking.Film

/-! Extract the selected lower representatives from the returned
tower masks. Each contributing list node is copied at most once. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset MM Emit

variable {K : Type} [Field K] {N n m k d : ℕ}
    {G : Records (Fin N) K} {S : Finset (Fin N)}
    {s : Shape n} {a : s.Tape (Fin N)} {w : Web K s} {f : Fin m → Fin N}
variable {u : Data K N} {b : Fin n → Fin N}

def selectedLow (b : Fin n → Fin N) (r : Flags n) : Result (List (Fin N)) :=
  let t := Seq.all n
  let i := Seq.select (fun j => ⟨r j,1⟩) t.value
  let v := Seq.maps (fun j => ⟨b j,1⟩) i.value
  ⟨v.value,1+t.cost+2+i.cost+2+v.cost⟩

theorem selectedLow_spec (b : Fin n → Fin N) (r : Flags n) :
    (selectedLow b r).value.toFinset = (Schur.mask r).image b ∧
    (selectedLow b r).value.length ≤ n ∧ (selectedLow b r).cost ≤ 16+27*n := by
  obtain ⟨x,c⟩ := Seq.select_le (T:=1) (fun j => ⟨r j,1⟩)
    (List.finRange n) r (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨y,z⟩ := Seq.maps_le (T:=1) (fun j => ⟨b j,1⟩)
    ((List.finRange n).filter r) b (fun _ => rfl) (fun _ => le_rfl)
  have t := List.length_filter_le r (List.finRange n)
  rw [List.length_finRange] at c t
  simp only [selectedLow,Seq.all_eq,x,y,List.length_map]
  exact ⟨by ext; simp,t,by omega⟩

def unroll : {n : ℕ} → (s : Shape n) → s.Tape (Fin N) → s.Masks → Result (List (Fin N))
  | _,.base _,b,r =>
    let v := selectedLow b r
    ⟨v.value,2+2+v.cost⟩
  | _,.step s _,a,r =>
    let v := unroll s a.1 r.1
    let y := selectedLow a.2 r.2
    let z := Seq.join v.value y.value
    ⟨z.value,2+1+4+3+v.cost+2+y.cost+2+z.cost⟩

theorem unroll_spec (a : s.Tape (Fin N)) (r : s.Masks) :
    (unroll s a r).value.toFinset = s.printed a (s.marked r) ∧
    (unroll s a r).value.length ≤ s.size ∧ (unroll s a r).cost ≤ 36*s.size := by
  induction s with
  | base n =>
    obtain ⟨e,p,c⟩ := selectedLow_spec a r
    simp only [unroll,Shape.marked,Shape.printed,e,Shape.size]
    exact ⟨trivial,by omega,by omega⟩
  | step s n ih =>
    obtain ⟨u,h,k⟩ := ih a.1 r.1
    obtain ⟨e,p,c⟩ := selectedLow_spec a.2 r.2
    simp only [unroll,Shape.marked,Shape.printed,Seq.join_eq,List.length_append,
      List.toFinset_append,e,u,Shape.size]
    exact ⟨union_comm _ _,by omega,by omega⟩

end FastLDMI.Blocking.Root
