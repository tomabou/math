import FastLDMI.Blocking.RowsOf

/-! A linear enumeration of forced edges, source incidences and the
cross-products of different blocks. Duplicates are harmless. -/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} 
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}

namespace Deck

variable {Z : List (Slot V E)} {p : Slot V E} {a₀ b₀ : List V}


def both (f : U → Option U) (i : U) :=
  match f i with
  | none => []
  | some j => [(i,j),(j,i)]

def forced (f : U → Option U) (L : List U) := L.flatMap (both f)

theorem forced_mem {f : U → Option U} {Q : List U} (m : i ∈ Q) (e : f i = some j) :
    (i,j) ∈ forced f Q ∧ (j,i) ∈ forced f Q :=
  ⟨List.mem_flatMap.mpr ⟨_,m,by simp [both,e]⟩,
    List.mem_flatMap.mpr ⟨_,m,by simp [both,e]⟩⟩

theorem forced_le (f : U → Option U) (Q : List U) :
    (forced f Q).length ≤ 2*Q.length := by
  induction Q with
  | nil => simp [forced]
  | cons i Q ih =>
    unfold forced at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,both]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

variable [DecidableEq V]

def pairs (Z : List (Slot V E)) (c : V) :=
  line Z false (only c) ×ˢ line Z false (except c)

def touches (Z : List (Slot V E)) (bb : List V) (f : Addr Z.length → Option (Addr Z.length)) :=
  let all := List.finRange (Z.length+Z.length+1)
  let src := line Z true (fun _ => false)
  forced f all ++ (src ×ˢ all ++ all ×ˢ src) ++ bb.flatMap (pairs Z)

variable {i j : Addr Z.length} {f : Addr Z.length → Option (Addr Z.length)}

theorem by_force (b : f i = some j ∨ f j = some i) : (i,j) ∈ touches Z b₀ f := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rcases b with e|e
  · exact (forced_mem (by simp) e).1
  exact (forced_mem (by simp) e).2

theorem by_source (a : reader Z i = some ((c,.source),false)) :
    (i,j) ∈ touches Z b₀ f ∧ (j,i) ∈ touches Z b₀ f := by
  have m := line_mem (s:=true) (f:=fun _ => false) a rfl
  have t : j ∈ List.finRange (Z.length+Z.length+1) := by simp
  exact ⟨List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_product.mpr ⟨m,t⟩))),
    List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_product.mpr ⟨t,m⟩)))⟩

theorem by_block {r t : Role E} (a : reader Z i = some ((c,r),false))
    (b : reader Z j = some ((x,t),false)) (u : r ≠ .source) (v : t ≠ .source)
    (h : c ≠ x) (m : c ∈ b₀) : (i,j) ∈ touches Z b₀ f := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,m,
    List.mem_product.mpr ⟨line_mem a ?_,line_mem b ?_⟩⟩)
  · cases r <;> simp_all [classOf,only]
  cases t <;> simp_all [classOf,except,h.symm]

theorem touches_le (s : Setup S B n L a₀ b₀)
    (f : Addr (plate a₀ b₀ n L).length → Option (Addr (plate a₀ b₀ n L).length)) :
    let Z := plate a₀ b₀ n L
    let N := Z.length + Z.length + 1
    (touches Z b₀ f).length ≤ 2*N + 2*a₀.length*N +
      ∑ c ∈ B, volume n L c * ∑ x ∈ B.erase c, volume n L x := by
  have z : b₀.toFinset = B := by ext; simp [s.block]
  simp only [touches,List.length_append,List.length_product,List.length_finRange,source_line]
  apply Nat.add_le_add
  · have a := forced_le f (List.finRange _)
    rw [List.length_finRange] at a
    nlinarith
  rw [List.length_flatMap,← List.sum_toFinset _ s.uniqueB,z]
  refine sum_le_sum ?_
  intro c m
  rw [pairs,List.length_product,single_line s m,other_line s]

end Deck
end
end FastLDMI.Blocking

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}


namespace Listed
variable {ss bb : List (V T I R)} (l : Listed F P H ss bb)

theorem volume_le (t : Truth M F d P u) (r : Ready F d P u B) (m : c ∈ blocks F P H) :
    Deck.volume (width d B) (packets d B) c ≤ 3*(pocket P c).card := by
  have a := r.atBlock t.toRows m
  have := a.size.trans (crew_le ..)
  have := a.bound
  unfold Deck.volume width
  omega

include l in
theorem pairs_le (f : Focus M F d P H) (t : Truth M F d P u) (r : Ready F d P u B)
    (out : Deck.Addr (Chart d B ss bb).length → Option (Deck.Addr (Chart d B ss bb).length)) :
    (Deck.touches (Chart d B ss bb) bb out).length ≤
      18*(H.card+1)*(1+ss.length) + 9*(increase P H).card := by
  apply (Deck.touches_le (l.setup t r) out).trans
  apply Nat.add_le_add
  · have a := l.bounded f t r
    unfold Chart at a
    nlinarith
  apply le_trans _ (Nat.mul_le_mul_left 9 f.cross)
  rw [mul_sum]
  apply sum_le_sum
  intro c m
  have e :
      ∑ x ∈ (blocks F P H).erase c, Deck.volume (width d B) (packets d B) x ≤
        3*(H \ pocket P c).card := by
    apply le_trans _ (Nat.mul_le_mul_left 3 (f.others m))
    rw [mul_sum]
    exact sum_le_sum (fun _ z => volume_le t r (mem_erase.mp z).2)
  apply (Nat.mul_le_mul (volume_le t r m) e).trans
  exact le_of_eq (by ring)

end Listed

end
end FastLDMI.Blocking.Regions
