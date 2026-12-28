import GMP.Refresh.Home

/-!
# Transport of binary cuts

When the physical evaluations are preserved, the binary cut is
preserved up to addition of one constant. This holds for the entire
permanent universe, including numbers not used as vertices.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Names GMP.Refresh
open GMP.Search.Ordered.Input
open GMP.Panels (FrozenChart)
open UMP.HI Finset Matrix

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u v : Node n m}
    {rank rank' rot rot' : ℕ → ℕ} {C E : SignalSpace n m}

variable (B : h.Bag) {B' : h.Bag}

local notation "heightAt" => Refresh.tone
local notation "residue" => Refresh.wave


theorem wave_constant (r : Tour.Realizes G B.activeAt rot rank)
    (r' : Tour.Realizes G B'.activeAt rot' rank')
    (l : ∀ x, C x ≠ 0 → B.basisFlag x = true)
    (g : ∀ x, E x ≠ 0 → B'.basisFlag x = true)
    (same : ∀ x, Ground h.roots x → (C + B.current *ᵥ C) x = (E + B'.current *ᵥ E) x)
    (i : ℕ) :
    residue rank C n + residue rank' E n = residue rank C i + residue rank' E i := by
  let z (j : ℕ) := residue rank C j + residue rank' E j
  have d : ∀ e < 2*m+n, B.activeAt e = true →
      z (Tour.home G (Tour.arc (n+1) e false)) = z (Tour.home G (Tour.arc (n+1) e true)) := by
    intro e he yes
    obtain ⟨x,rfl,hx⟩ := B.active_ground he yes
    change z (Tour.home G (endsOf x false)) = z (Tour.home G (endsOf x true))
    unfold z
    rw [B.wave_ends r l hx, B'.wave_ends r' g hx, B.wave_ends r l hx, B'.wave_ends r' g hx]
    apply (show ∀ a b c d : Bit, a+b = c+d → a+c = b+d by decide)
    rw [B.wave_edge r l hx, B'.wave_edge r' g hx, same x hx]
  rw [B.wave_home r l i,B'.wave_home r' g i]
  exact B.spanning.connected (fun t => z n = z t)
    (fun e he y => iff_of_eq (congrArg (z n = ·) (d e he y)))
    n (Nat.lt_succ_self n) _ (r.rotation.fit _ (clip_lt n m i)) rfl

theorem voice_move (r : Tour.Realizes G B.activeAt rot rank)
    (r' : Tour.Realizes G B'.activeAt rot' rank')
    (l : ∀ x, C x ≠ 0 → B.basisFlag x = true)
    (g : ∀ x, E x ≠ 0 → B'.basisFlag x = true)
    (same : ∀ x, Ground h.roots x → (C + B.current *ᵥ C) x = (E + B'.current *ᵥ E) x) :
    ∃ b : Bool, voice rank' E = Four.Scene.add (voice rank C) (fun _ => b) := by
  refine ⟨decide (residue rank C n + residue rank' E n ≠ 0),?_⟩
  funext i
  exact (show ∀ a b c : Bit, c = a+b →
    decide (b ≠ 0) = (decide (a ≠ 0) ^^ decide (c ≠ 0)) by decide)
      _ _ _ (B.wave_constant r r' l g same i)

end GMP.Panels.FrozenChart.Bag

