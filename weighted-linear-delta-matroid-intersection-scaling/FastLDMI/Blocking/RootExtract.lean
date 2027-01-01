import FastLDMI.Blocking.Unroll
import FastLDMI.Blocking.Bitmap

/-! Mark low representatives in a dense bit vector, then read each
physical address once per output list. The record list includes both
endpoints of every selected pair, with no duplicate addresses. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset MM Emit

variable {K : Type} [Field K] {N n m k d : ℕ}
    {G : Records (Fin N) K} {S : Finset (Fin N)}
    {s : Shape n} {a : s.Tape (Fin N)} {w : Web K s} {f : Fin m → Fin N}
variable {u : Data K N} {b : Fin n → Fin N}
variable {X : Finset (Fin N)} {r : s.Masks} {v : Film K N}

abbrev Support (N : ℕ) := List (Fin N) × List (Fin N)

def sourceFlag (u : Data K N) (x : Flags N) (i : Fin N) :=
  (⟨x i && u.source i,1+2+1⟩ : Result Bool)

def pairedFlag (u : Data K N) (x : Flags N) (i : Fin N) :=
  (⟨u.record i && (x i || x (u.mate i)),2+1+2+1+1+1⟩ : Result Bool)

def support (u : Data K N) (x : Flags N) : Result (Support N) :=
  let t := Seq.all N
  let j := Seq.select (sourceFlag u x) t.value
  let q := Seq.select (pairedFlag u x) t.value
  ⟨(j.value,q.value),1+t.cost+3+j.cost+3+q.cost+2⟩

structure ListedSupport (G : Records (Fin N) K) (S X : Finset (Fin N))
    (v : Support N) : Prop where
  start : v.1.toFinset = X ∩ S
  steps : v.2.toFinset = twins G X
  unique : v.1.Nodup
  same : v.2.Nodup

theorem twins_mem (G : Records (Fin N) K) (X : Finset (Fin N)) (i : Fin N) :
    i ∈ twins G X ↔ i ∈ G.E ∧ (i ∈ X ∨ G.m i ∈ X) := by
  constructor
  · intro m
    refine ⟨twins_sub _ _ m,?_⟩
    rcases mem_union.mp m with a|a
    · exact .inl (mem_inter.mp a).1
    obtain ⟨j,x,rfl⟩ := mem_image.mp a
    exact .inr (by rw [G.paired.inv (mem_inter.mp x).2]; exact (mem_inter.mp x).1)
  rintro ⟨h,j|j⟩
  · exact mem_union_left _ (mem_inter.mpr ⟨j,h⟩)
  exact mem_union_right _ (mem_image.mpr
    ⟨G.m i,mem_inter.mpr ⟨j,G.paired.mem h⟩,G.paired.inv h⟩)

theorem support_spec (h : Exact G S u) (x : Flags N) (p : ∀ i, x i = true ↔ i ∈ X) :
    ListedSupport G S X (support u x).value ∧ (support u x).cost ≤ 20+38*N := by
  obtain ⟨j,c⟩ := Seq.select_le (T:=4) (sourceFlag u x) (List.finRange N)
    (fun i => (sourceFlag u x i).value) (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨q,z⟩ := Seq.select_le (T:=8) (pairedFlag u x) (List.finRange N)
    (fun i => (pairedFlag u x i).value) (fun _ => rfl) (fun _ => le_rfl)
  rw [List.length_finRange] at c z
  simp only [support,Seq.all_eq,j,q]
  refine ⟨⟨?_,?_,(List.nodup_finRange _).filter _,(List.nodup_finRange _).filter _⟩,by omega⟩
  · ext i; simp [sourceFlag,p,h.source]
  ext i; simp [pairedFlag,p,h.record,h.mate,twins_mem]

def extract (u : Data K N) (v : Film K N) (t : v.shape.Masks) : Result (Support N) :=
  let L := unroll v.shape v.tape t
  let x := finBits L.value
  let z := support u x.value
  ⟨z.value,2+3+L.cost+1+x.cost+2+z.cost⟩

theorem extract_spec (h : Exact G S u) (v : Film K N) (t : v.shape.Masks) :
    let r := extract u v t
    ListedSupport G S (v.shape.printed v.tape (v.shape.marked t)) r.value ∧
    r.cost ≤ 37+42*N+44*v.shape.size := by
  obtain ⟨a,b,c⟩ := unroll_spec v.tape t
  obtain ⟨x,y⟩ := finBits_spec (unroll v.shape v.tape t).value
  have e (i) : (finBits (unroll v.shape v.tape t).value).value i = true ↔
      i ∈ v.shape.printed v.tape (v.shape.marked t) := by rw [x,a,decide_eq_true_eq]
  obtain ⟨p,q⟩ := support_spec h _ e
  exact ⟨p,by simp only [extract]; omega⟩

end FastLDMI.Blocking.Root
