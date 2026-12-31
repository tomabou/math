import Rank2.Internal.Trio

/-! The short closing phase. In a three-site obstruction, changing one
coordinate forces the opposite pair to be present as soon as both
the old and the new predicted row pass the local tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree Live orient)

variable {m : ℕ} {K : Type} [Field K] {s d : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {T : Tree s}
    {r i j : Fin m} {z : K} {u : Fin m → K}

def Keeps (C S : Mid m K) (b : Right m K) (d : Support m) : Prop :=
  ∀ i j, d i = true → d j = true → wedge C b i j ≠ 0 →
    wedge (advance C S) (moveR C S b) i j ≠ 0

structure Move (T : Tree s) (C : Mid m K) (b : Right m K) (u : Fin m → K)
    (d : Support m) (r : Fin m) (z : K) (S : Mid m K) : Prop where
  regular : Resolves C (scales (spike r z)) S
  safe : Safe T (advance C S) (moveR C S b)
  old : Active (moveL C S (T.predicted C b)) (moveR C S b) d
  current : Witness (T.predicted C b) C b (Function.update u r z)
  next : Witness (T.predicted (advance C S) (moveR C S b)) (advance C S)
    (moveR C S b) (u - spike r z)
  keeps : Keeps C S b d

theorem triple_shift {a : Left m K} (h : Local a C b (trio r i j))
    (hr : Resolves C (scales (spike r z)) S) :
    a*S*b = 0 ∧ Single (moveL C S a) (advance C S) (moveR C S b) i ∧
      Single (moveL C S a) (advance C S) (moveR C S b) j := by
  have h1 := h.vanishes_pair (trio_one ..) (trio_two ..) (w := pairMask r i)
    (fun _ hv => by simpa [pairMask] using hv) (0 : Fin m → K)
  have h2 := h.vanishes_pair (trio_one ..) (trio_three ..) (w := pairMask r j)
    (fun _ hv => by simpa [pairMask] using hv) (0 : Fin m → K)
  have hi : Supported (pairMask r i) (spike r z) := spike_supported (by simp [pairMask]) _
  have hj : Supported (pairMask r j) (spike r z) := spike_supported (by simp [pairMask]) _
  exact ⟨h1.atPoint _ hi hr,(h1.shift le_rfl hi hr 0).single (by simp [pairMask]),
    (h2.shift le_rfl hj hr 0).single (by simp [pairMask])⟩

theorem extra_pair (h : Local a C b (trio r i j)) (hu : Supported (trio r i j) u)
    (hr : Resolves C (scales (spike r z)) S)
    (ha : Active (moveL C S a) (moveR C S b) (trio r i j))
    (hw : Witness a C b (Function.update u r z))
    (hij : wedge (advance C S) (moveR C S b) i j = 0)
    (hji : wedge (advance C S) (moveR C S b) j i = 0) : False := by
  obtain ⟨hz,hs1,hs2⟩ := triple_shift h hr
  have hl := silent_pair ha (trio_two ..) (trio_three ..) hs1 hs2 hij hji
  let y := Function.update u r 0
  have he : Function.update u r z = spike r z + y := by
    funext k
    by_cases hk : k = r <;> simp [y,spike_apply,hk]
  have hy (k) (hi : k ≠ i) (hj : k ≠ j) : y k = 0 := by
    by_cases hk : k = r
    · simp [y,hk]
    · simpa [y,hk] using hu k (by simp [trio,hk,hi,hj])
  obtain ⟨ht,hn⟩ := hw
  rw [he,scales_add] at ht hn
  have hv := of_regular (after_regular hr ht)
  have h0 := hl.test_pair (i := i) (j := j) (by simp [pairMask]) (by simp [pairMask]) hy hv
  apply hn
  rw [transfer_move hr (of_regular ht) hv,hz,h0,add_zero]

theorem wedge_swap (h : Local a C b d) (ha : Active a b d) (hi : d i = true)
    (hj : d j = true) (he : wedge C b i j = 0) : wedge C b j i = 0 := by
  have hz := hit_of_wedge (ha i hi).2 (h.single _ hi).first he
  have hm := (h.two hi hj).ij
  rw [mixed,hz,zero_add] at hm
  exact wedge_of_hit (ha j hj).1 (h.single _ hj).first hm

theorem Move.forces (h : Move T C b u (trio r i j) r z S)
    (hd : trio r i j ≤ s) (hu : Supported (trio r i j) u)
    (hl : Local (T.predicted C b) C b (trio r i j))
    (hp : Local (T.predicted (advance C S) (moveR C S b)) (advance C S) (moveR C S b)
      (trio r i j)) :
    wedge (advance C S) (moveR C S b) i j ≠ 0 := by
  intro he
  have hf := wedge_swap hp (h.safe.active.mono hd) (trio_two ..) (trio_three ..) he
  exact extra_pair hl hu h.regular h.old h.current he hf

theorem complete_three (h : Local a C b (trio r i j)) (ha : Active a b (trio r i j))
    (hr : wedge C b i j ≠ 0) (hi : wedge C b j r ≠ 0) (hj : wedge C b r i ≠ 0) :
    Complete a C b (trio r i j) := by
  have hn {k l} (hk : trio r i j k = true) (hl : trio r i j l = true)
      (he : wedge C b k l ≠ 0) : hit a C b k l ≠ 0 ∧ hit a C b l k ≠ 0 := by
    have hh : hit a C b k l ≠ 0 := fun hv =>
      he (wedge_of_hit (ha k hk).1 (h.single _ hk).first hv)
    have hm := (h.two hk hl).ij
    refine ⟨hh,fun hz => hh ?_⟩
    simpa [mixed,hz] using hm
  obtain ⟨hij,hji⟩ := hn (trio_two ..) (trio_three ..) hr
  obtain ⟨hjr,hrj⟩ := hn (trio_three ..) (trio_one ..) hi
  obtain ⟨hri,hir⟩ := hn (trio_one ..) (trio_two ..) hj
  intro k l hkl hk hl
  rcases mem_trio.mp hk with rfl | rfl | rfl <;>
    rcases mem_trio.mp hl with rfl | rfl | rfl <;> first | assumption | contradiction

end Rank2.Internal.Bridge
