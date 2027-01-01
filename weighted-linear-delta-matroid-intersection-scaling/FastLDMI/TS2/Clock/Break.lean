import FastLDMI.TS2.Clock.Pass

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

variable {E : ℕ} {Q : Msg a K} {U : Edits a K} {G : Surface a K}

variable {T S : Type} {op : Machine T S a K} {view : S → Surface a K}
    {L M : Queue T a K} {x y z : S} {j : Job T a K}

variable {go : Solver T S a K}

def partition (δ : MM.Bank) (go : Solver T S a K) (L M : Queue T a K) (Y : Msg a K) (x : S) := do
  let R ← one L
  let w ← split R Y
  let f ← Pulse.fst w
  let g ← Pulse.snd w
  let v ← go L f x
  resume δ go M g v

def charge (l r n E d : ℕ) : ℕ :=
  2+1+(2+1+(3+r*12+1+(150*E*(l+r+1)+1+(bill n E r+d+1+(14+l*12)))))
def fee (l r n E c d : ℕ) : ℕ :=
  3+l*12+1+(6+l*25+1+(2+1+(2+1+(bill n E l+c+1+charge l r n E d))))
def tax (m t : ℕ) : ℕ := 10+(8+10*m+1+(2+1+(2+1+t)))

theorem split_time (b : Budget δ K a D E) (m : 1 ≤ l+r) (n c d : ℕ) :
    tax (l+r) (fee l r n E c d) ≤ bill (n+1) E (l+r) + (c+d) := by
  have y := payment (show 1 ≤ E by have := b.room; omega) m n c d
  unfold tax fee charge
  omega

theorem partition_ok (h : Runs go op view n D E) (b : Budget δ K a D E)
    (t : Trace op view (L++M) x z c) (l : 0 < L.length) (r : 0 < M.length)
    (i : L.length ≤ 2^n) (j : M.length ≤ 2^n) (m : mass (L++M) ≤ D) :
    10+(8+10*mass (L++M)+1+(2+1+(2+1+
      (partition δ go L M (replies (view x) (raw (L++M))) x).time))) ≤
      bill (n+1) E (mass (L++M))+c ∧
    changes view x z (mass (L++M))
      (partition δ go L M (replies (view x) (raw (L++M))) x).val := by
  obtain ⟨y,u,v,H,G,w⟩ := t.split
  rw [mass_append] at m ⊢
  have e := h H l i (by omega)
  obtain ⟨z₀,t₀⟩ := one_ok L
  have q := size L
  obtain ⟨z₁,t₁⟩ := split_ok (raw L) (replies (view x) (raw L))
    (replies (view x) (raw M)) (by simp [replies])
  rw [raw_append]
  have add : replies (view x) (raw L ++ raw M) =
      replies (view x) (raw L) ++ replies (view x) (raw M) := List.map_append
  rw [add]
  have time := split_time b (show 1 ≤ mass L+mass M by omega) n u v
  have total : (partition δ go L M (replies (view x) (raw L) ++ replies (view x) (raw M)) x).Ensures
      (changes view x z (mass L+mass M))
      (fee (mass L) (mass M) n E u v) := by
    unfold partition fee charge
    apply Pulse.fixed z₀ t₀
    apply Pulse.fixed z₁ (t₁.trans (show _ ≤ 6+mass L*25 by omega))
    apply Pulse.after_time (n:=2) le_rfl
    apply Pulse.after_time (n:=2) le_rfl
    apply Pulse.Ensures.then_do e
    exact fun _ g => resume_ok h b G r j m g
  refine ⟨?_,total.1⟩
  have lb := total.2
  unfold tax at time
  omega

end Clock

end
end FastLDMI.TS2
