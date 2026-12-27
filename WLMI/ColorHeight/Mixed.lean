import WLMI.ColorHeight.Products

/-! # Combining prefix bounds with operation provenance

A trace can use a short rational operand directly, or present the usual
bounded-level certificate. Both forms survive arbitrary prefixes and joins.
This allows the same global polynomial to cover product searches and price
updates in one candidate execution.
-/
noncomputable section
namespace WLMI.ColorHeight
open History Twin BodyHeight WeightBits Setup
variable {n u d r b k : ℕ} {w : Fin n → ℚ} {s t : List Event} {x : V} {c : Twin.Tree}

def Mixed (w : Fin n → ℚ) (u d : ℕ) (s : List Event) : Prop :=
  ∀ a e b, s = a ++ e :: b → e.1 ≠ .nmul →
    Guard (budget a.length) e.1 e.2 ∨ Controlled (Level w u a d) e

theorem Mixed.from_clock (h : Timely 0 s) : Mixed w u d s := by
  intro a e b he hn
  have g := h _ _ _ he hn
  rw [Nat.zero_add] at g
  exact .inl g

theorem Mixed.from_segment (h : Segment w u d s) : Mixed w u d s := by
  intro a e b he _
  exact .inr (by simpa only [List.nil_append,List.append_nil] using h _ _ _ he [] [])

theorem Mixed.cut (h : Mixed w u d (s ++ t)) : Mixed w u d s := by
  intro a e b eq
  rw [eq] at h
  exact h a e (b ++ t) (by rw [List.append_assoc,List.cons_append])

theorem Mixed.append (h : Mixed w u d s) (g : Mixed w u d t) :
    Mixed w u d (s ++ t) := by
  intro a e b eq hn
  have step : ∀ l, t = l ++ e :: b → a = s ++ l →
      Guard (budget a.length) e.1 e.2 ∨ Controlled (Level w u a d) e := by
    intro l hl ha
    rw [ha]
    rcases g _ _ _ hl hn with hg|hg
    · exact .inl (guard_mono (fun _ => hg)
        (by unfold budget; rw [List.length_append]; omega) hn)
    · exact .inr (hg.mono (fun _ hy => by simpa only [List.append_nil] using hy.embed s []))
  rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,hl⟩|⟨l,ha,hl⟩
  · exact step l hl rfl
  · cases l with
    | nil =>
      rw [List.append_nil] at ha
      exact step [] hl.symm (by simpa only [List.append_nil] using ha.symm)
    | cons z l =>
      rw [List.cons_append,List.cons.injEq] at hl
      rw [←hl.1] at ha
      exact h _ _ _ ha hn

theorem Mixed.checked (h : Mixed w u d s) (hu : u ≤ 2^b)
    (ha : ∀ e ∈ s, opPeak e.1 ≤ 2^b) :
    History.Checked (real_policy ((radius w b s.length)^(d+1))) s := by
  intro e he hn
  obtain ⟨a,t,hs⟩ := List.append_of_mem he
  rcases h _ _ _ hs hn with hg|hg
  · have hl : budget a.length ≤ radius w b s.length := by
      unfold budget radius
      rw [hs,List.length_append]
      omega
    exact guard_mono (fun _ => hg) (hl.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)) hn
  · have he : Controlled (Level w u s d) e := by
      rw [hs]
      exact hg.mono (fun _ hv => hv.extend _)
    exact controlled_guard (fun _ hv => level_size hu ha hv) he

variable {p : Compiler} {A B : Tab ℚ r n} {ξ : Tape p r n}

theorem actual (hb : width p r n ≤ 2^b)
    (hc : Mixed w (width p r n) d (trace p A B w ξ)) :
    RealRun (body p (input A B w) ξ) (BodyHeight.budget w b (trace p A B w ξ).length d) := by
  let c := (p.run (r,n)).1.2
  let x : V := .prod (inputValue (input A B w)) ((p.run (r,n)).1.1.load ξ)
  let t := (trace p A B w ξ).length
  let k := (radius w b t)^(d+1)
  have hx : (real_policy k).Good (WeightBits.initial k w) x :=
    RealLeaves.cover (start_good k A B w _ ξ)
  have hw : Within b c := hb
  obtain ⟨s,he,hr,ho⟩ := (preserve (c:=c) (real_static k _) hx).collect
    (hc.checked hb (hw.observed_peak x))
  have hs : s.bound ≤ BodyHeight.budget w b t d := Ext.growth he
  exact ⟨s.den,s.pos,s.small.trans (Nat.pow_le_pow_right (by decide) hs),
    fun e h => ⟨RealLeaves.mono (hr e h).1 hs,RealLeaves.mono (hr e h).2 hs⟩,
    RealLeaves.mono ho hs⟩

def Uniform (p : Compiler) : Prop :=
  ∃ d, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    Mixed w (width p r n) d (trace p A B w ξ)

variable {D : ℕ}

theorem short_real_run (hs : ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M*(1+r+n)^e))
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hl : Uniform p) : ShortRealRun p := by
  obtain ⟨d,hd⟩ := hl
  obtain ⟨N,f,hcode⟩ := hs
  let F := 1 + 3*D + N + 4
  refine ⟨F^(d+2),(f+4)*(d+2),?_⟩
  intro r n A B w ξ
  let b := inputBits A B w
  let t := (trace p A B w ξ).length
  let m := N*(1+r+n)^f
  have hb : 1 ≤ b := by unfold b inputBits; omega
  have ht' : t ≤ D*b^4 := (Nat.le_add_left ..).trans ((record_count p (input A B w) ξ).trans
    ((ht r n A B w ξ).trans (worst_le A B w D)))
  have hx : 1+r+n ≤ b := by unfold b inputBits; omega
  have h₀ : 1 ≤ b^(f+4) := Nat.one_le_pow _ _ hb
  have h₁ : weightBits w ≤ b^(f+4) :=
    (show weightBits w ≤ b by unfold b inputBits; omega).trans
      (Nat.le_self_pow (by omega) _)
  have h₂ := ht'.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hb (Nat.le_add_left 4 f)))
  have h₃ : m ≤ N*b^(f+4) := Nat.mul_le_mul_left N
    ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hb (Nat.le_add_right ..)))
  have h₄ : radius w m t ≤ F*b^(f+4) := by
    unfold radius F
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  apply (actual (p:=p) (hcode r n).2.2 (hd r n A B w ξ)).mono
  have h₅ : 1 ≤ (radius w m t)^(d+1) := Nat.one_le_pow _ _ (by unfold radius; omega)
  apply (product_step (w:=w) (b:=m) (t:=t) h₅).trans
  rw [← pow_succ, pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h₄ _

end WLMI.ColorHeight
