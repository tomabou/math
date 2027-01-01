import FastLDMI.Blocking.SeqPack
import FastLDMI.Blocking.BlueprintRoot

/-!
One pass for each low band. The array header stores its actual size.
No rectangular block is padded to the width of the ambient table.
-/

namespace FastLDMI.Blocking.Root
open LDMI Finset MM Emit

variable {K : Type} [Field K] {N n m k d : ℕ}
    {G : Records (Fin N) K} {S : Finset (Fin N)}
    {s : Shape n} {a : s.Tape (Fin N)} {w : Web K s} {f : Fin m → Fin N}

structure Data (K : Type) (N : ℕ) where
  A : LDMI.Mat (Fin N) K
  source : Fin N → Bool
  record : Fin N → Bool
  price : Fin N → ℤ
  mate : Fin N → Fin N

structure Exact (G : Records (Fin N) K) (S : Finset (Fin N)) (u : Data K N) : Prop where
  source : ∀ i, u.source i = true ↔ i ∈ S
  record : ∀ i, u.record i = true ↔ i ∈ G.E
  mat : u.A = G.A
  grade : u.price = G.g
  mate : u.mate = G.m

variable {u : Data K N}

abbrev Page (N : ℕ) := Σ n, Fin n → Fin N

def packPage (L : List (Fin N)) : Result (Page N) :=
  let v := Seq.pack L
  ⟨⟨v.value.size,fun i => v.value[i.val]⟩,1+v.cost+1+2⟩

theorem packPage_spec (L : List (Fin N)) (h : L.Nodup) (p : ∀ i, i ∈ L ↔ i ∈ S) :
    Names (packPage L).value.2 S ∧ (packPage L).cost ≤ 15+15*L.length := by
  obtain ⟨v,c⟩ := Seq.pack_spec L
  have e : Names (Seq.pack L).value.toList.get S := by
    rw [v]
    exact ⟨List.nodup_iff_injective_get.mp h,fun i => (p _).mp (List.get_mem L i),
      fun i m => List.mem_iff_get.mp ((p i).mpr m)⟩
  simp only [packPage,c]
  exact ⟨e,by omega⟩

def bandFlag (u : Data K N) (k : ℕ) (i : Fin N) : Result Bool :=
  ⟨(u.source i || u.record i) && decide (u.price i = (k:ℤ)),2+2+1+2+1+1+1⟩

def page (u : Data K N) (k : ℕ) : Result (Page N) :=
  let t := Seq.all N
  let r := Seq.select (bandFlag u k) t.value
  let q := packPage r.value
  ⟨q.value,1+t.cost+3+r.cost+1+q.cost⟩

theorem page_spec (h : Exact G S u) (k : ℕ) :
    Names (page u k).value.2 (band G S k) ∧ (page u k).cost ≤ 30+41*N := by
  let p := fun i => (bandFlag u k i).value
  obtain ⟨t,v⟩ := Seq.select_le (T:=10) (bandFlag u k) (List.finRange N) p
    (fun _ => rfl) (fun _ => le_rfl)
  have b (i) : i ∈ (List.finRange N).filter p ↔ i ∈ band G S k := by
    simp [p,bandFlag,band,h.source,h.grade,h.record]
  obtain ⟨a,c⟩ := packPage_spec _ ((List.nodup_finRange N).filter p) b
  have l := List.length_filter_le p (List.finRange N)
  rw [List.length_finRange] at v l
  dsimp only [page]
  rw [Seq.all_eq]
  dsimp only
  rw [t]
  exact ⟨a,by omega⟩

end FastLDMI.Blocking.Root
