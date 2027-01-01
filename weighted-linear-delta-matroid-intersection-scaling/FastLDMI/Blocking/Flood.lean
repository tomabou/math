import FastLDMI.Blocking.HitsRun
import FastLDMI.Blocking.Bridges

/-! Traverse each row support, retaining the active wires already computed. -/

namespace FastLDMI.Blocking.Forest
open Root Sparse MM
open Sparse.Step (fee)

variable {K W : Type} [Field K] [DecidableEq K] {n : ℕ}
    {A : Fin n → Prop} {B : Mat K n} {L : List (Branch (Fin n) W)}
    {S : List (Tag n W)} {R : Index n W} {T : Cols n} {H : List (Link n W)}

def Listed (B : Mat K n) (T : Cols n) :=
  Indexed (fun _ => True) (fun i j => B j i) T

def floodRun (B : Mat K n) (T : Cols n) (R : Index n W) (H : List (Link n W)) :
    List (Fin n) → Result (List (Link n W))
  | [] => ⟨H,3⟩
  | i::is =>
    let t := floodRun B T R H is
    let c := lookup T i
    let w := hitsRun B R i t.value c.value.2
    ⟨w.value,2+2+1+t.cost+c.cost+1+1+w.cost⟩

theorem flood_aux (b : Labelled A B L S) (k : References A B S R) (d : Induced S)
    (m : Listed B T) (s : Sound B L H) (U : List (Fin n)) :
    let r := floodRun B T R H U
    H ⊆ r.value ∧ Sound B L r.value ∧
      (∀ i ∈ U, ∀ j, A j → plies B (arcs L) i j →
        ∃ u, A u ∧ arcs r.value i u) ∧
      r.value.length ≤ H.length + tally U (fun i => (T i).1) ∧
      r.cost ≤ (1+3*U.length+3301*tally U (fun i => (T i).1))*fee n := by
  have f := fee_ge n
  unfold Listed at m
  induction U with
  | nil => exact ⟨List.Subset.refl _,s,by simp,le_rfl,by simp [floodRun]; omega⟩
  | cons i is ih =>
    obtain ⟨sub,w,sat,len,cost⟩ := ih
    have support (x) : x ∈ (T i).2 ↔ B i x ≠ 0 := by simpa using m.mem x i
    obtain ⟨e,c⟩ := hitsRun_spec b k d i _ support (m.unique i) (floodRun B T R H is).value
    have h : (lookup T i).cost ≤ fee n :=
      (lookup_le T i).trans (by unfold Step.fee Core.fee; have := price_le n; omega)
    simp only [floodRun,show (lookup T i).value = T i from rfl,e,tally_cons,List.length_cons,
      List.forall_mem_cons]
    refine ⟨fun _ hx => List.mem_append_right _ (sub hx),
      (hits_sound b k i _).append w,⟨?_,?_⟩,?_,?_⟩
    · intro j hj r
      obtain ⟨v,hv,eq,g⟩ := hits_cover b k support hj r
      exact ⟨_,g,v,List.mem_append_left _ hv,.inl (Prod.ext eq rfl)⟩
    · intro a ha j hj r
      obtain ⟨v,g,e,he,u⟩ := sat a ha j hj r
      exact ⟨_,g,e,List.mem_append_right _ he,u⟩
    · have z : (hits B R i (T i).2).length ≤ (T i).1 := by
        rw [m.length]; exact List.length_filterMap_le ..
      rw [List.length_append]
      omega
    rw [← m.length] at c
    simp only [mul_add,add_mul,mul_one,one_mul,mul_assoc] at c cost ⊢
    omega

theorem arcs_mono {G : List (Link n W)} (sub : H ⊆ G) {i j : Fin n}
    (p : arcs H i j) : arcs G i j := by
  obtain ⟨e,he,u⟩ := p
  exact ⟨_,sub he,u⟩

theorem Chain.sub {G : List (Link n W)} (sub : H ⊆ G) {i j : Fin n}
    (p : Chain A (arcs H) i j) : Chain A (arcs G) i j := by
  induction p with
  | here hi => exact .here hi
  | step hi hj e => exact .step hi hj (arcs_mono sub e)
  | rev _ ih => exact .rev ih
  | join _ _ ih ik => exact .join ih ik

def wiresRun (B : Mat K n) (C T : Cols n) (S : List (Tag n W)) :
    Result (List (Link n W)) :=
  let h := bridgeRun B C S
  let r := refsRun K C S
  let u := every n
  let w := floodRun B T r.value h.value u.value
  ⟨w.value,h.cost+1+r.cost+1+u.cost+1+w.cost⟩

theorem wires_spec {C : Cols n} (b : Labelled A B L S) (d : Induced S)
    (m : Listed B T) (g : Indexed A B C) :
    let r := wiresRun B C T S
    Sound B L r.value ∧ Covers A (arcs r.value) (plies B (arcs L)) ∧
    r.value.length ≤ L.length + mass C + mass T ∧
    r.cost ≤ 3400*(1+L.length+n+mass C+mass T)*fee n := by
  obtain ⟨s,k,l,c⟩ := bridge_spec g b
  obtain ⟨eq,rc⟩ := refsRun_spec K C S
  have ref : References A B S (refsRun K C S).value := eq.symm ▸ refs_spec g S
  obtain ⟨sub,w,sat,len,cost⟩ := flood_aux b ref d m s (every n).value
  rw [every_tally,every_length] at cost
  rw [every_tally] at len
  rw [b.length] at rc
  have u := every_bound n
  have f := fee_ge n
  dsimp only [wiresRun]
  refine ⟨w,⟨fun _ _ => w.projects,?_,?_⟩,len.trans (Nat.add_le_add_right l _),?_⟩
  · exact fun i j q hi hj => (k i j q hi hj).sub sub
  · exact fun i j q _ hj => sat i (every_mem _ _) j hj q
  simp only [mass,mul_add,mul_one,add_mul,mul_assoc,one_mul] at c rc cost u ⊢
  omega

end FastLDMI.Blocking.Forest
