import WLMI.WideBits.Ingest

/-! # All prefixes of the compiled greedy fold -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary (Feeds handle)
variable {b h d k : ℕ} {x : V} {a : Twin.Tree}

theorem lists {X : Type} {c : Twin.Tree} (q : X → V) (z : X) (g : Fin h → X → X)
    (ha : OK k a x) (he : out a x = q z)
    (hc : ∀ i : Fin h, ∀ xs : List (Fin h),
      OK k c (.prod x (.prod (.nat i.val) (q (xs.foldr g z)))))
    (hs : ∀ (i : Fin h) y, out c (.prod x (.prod (.nat i.val) (q y))) = q (g i y)) :
    OK k (.fold h a c) x := by
  let f := fun (i : Fin h) (y : V) => observe c (.prod x (.prod (.nat i.val) y))
  have hstep (m : ℕ) (hm : m ≤ h) (xs : List (Fin h)) :
      ∀ e ∈ (Journal.countdown f m hm (q (xs.foldr g z))).events, charge e.1 e.2 ≤ 2^k := by
    induction m generalizing xs with
    | zero => simp only [Journal.countdown,Journal.events,List.not_mem_nil,false_implies,implies_true]
    | succ m ih =>
      intro e hh
      rw [Journal.countdown,ev_delay,events_bind,List.mem_append] at hh
      rcases hh with ha|hb
      · exact hc ⟨m,hm⟩ xs e ha
      · have heq : (f ⟨m,hm⟩ (q (xs.foldr g z))).erase.eval.1 =
            q ((⟨m,hm⟩::xs).foldr g z) := hs ⟨m,hm⟩ _
        rw [heq] at hb
        exact ih _ _ e hb
  intro e hh
  unfold ev at hh
  rw [observe,ev_delay,Journal.fold,events_bind,List.mem_append] at hh
  rcases hh with ht|ht
  · exact ha e ht
  · unfold out at he
    rw [he] at ht
    exact hstep h le_rfl [] e ht

theorem greedy (U : Fin h → Reduce.Vector ℚ d) (hu : Table rational (vectors U) b) :
    OK (level d b) (tree (Reduce.Elim.greedyCode (K:=ℚ) (h:=h) (d:=d)).program)
      ((source d h).repr U) := by
  apply seq
  · apply lists (state d h).repr (Reduce.Elim.beginState ℚ d h) (Reduce.Elim.ingest U)
    · exact free rfl
    · exact TraceCheck.repr (p:=Reduce.Elim.beginCode (h:=h) (d:=d))
        (Twin.Proofs.WLMI.Reduce.Elim.beginCode (base (@Eq ℚ)) (source d h)) U
    · intro i xs
      exact ingest U _ i hu (masked hu xs)
    · intro i z
      exact TraceCheck.repr (p:=Reduce.Elim.ingestCode)
        (Twin.Proofs.WLMI.Reduce.Elim.ingestCode (base (@Eq ℚ))) (U,i,z)
  · exact free rfl

end WLMI.WideBits
