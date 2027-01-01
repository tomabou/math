import WLMI.BodyHeight.Builders
import WLMI.Products.AmplifiedMap

/-! # Ordinary address products and the counted index power loop -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Model Model.Build Design.Power
variable {n u d t : ℕ} {w : Fin n → ℚ} {K X : Type} [Field K] [DecidableEq K]

theorem left_literal {f : X → ℕ} (p : Build K f t) (k : ℕ) (hk : k ≤ u)
    (h : Tame w u d (tree p.program)) :
    Tame w u d (tree (mulC (natural k) p).program) :=
  ((natural_factor (K:=K) (X:=X) k hk).mono (Nat.zero_le d)).knownL h (.inr rfl)

theorem right_literal {f : X → ℕ} (p : Build K f t) (k : ℕ) (hk : k ≤ u)
    (h : Tame w u d (tree p.program)) :
    Tame w u d (tree (mulC p (natural k)).program) :=
  ((natural_factor (K:=K) (X:=X) k hk).mono (Nat.zero_le d)).knownR h (.inr rfl)

theorem Clean.last {c : Twin.Tree} {x : V} {o : Instruction} (h : Clean w u d (observe c x))
    (g : ∀ L R, Controlled (Level w u (L ++ (observe c x).events ++ R) d)
      (o,(observe c x).erase.eval.1)) : Clean w u d (observe (.seq c (.atom o)) x) := by
  unfold Clean
  rw [observe,events_bind,atom_events]
  exact Segment.snoc h g

def bodyMul : Twin.Tree :=
  .seq (.pair (.seq (.atom .snd) (.atom .snd)) (.atom .fst)) (.atom .nmul)

theorem body_mul (x : V) (h : x.fst.natural ≤ max 1 u) :
    Clean w u d (observe bodyMul x) := by
  have hp : Tame w u d (.pair (.seq (.atom .snd) (.atom .snd)) (.atom .fst)) :=
    Tame.of_atoms ⟨⟨fun _ _ => trivial,fun _ _ => trivial⟩,fun _ _ => trivial⟩
  apply (hp x).last
  intro L R
  rw [pair_result,atom_result]
  exact Or.inr (Level.seed (.nat x.fst.natural h))

/-- Any number of multiplications by the initial index stays at the
same level. The hypothesis restricts only that base, never the accumulator. -/
theorem power_code (k : ℕ) (x : V) (h : x.natural ≤ max 1 u) :
    Clean w u d (observe (tree (powCode (K:=K) k).program) x) := by
  let pre := tree (countIn (K:=K) (X:=ℕ) (Y:=ℕ) k).program
  have hp : Tame w u d pre := by
    apply Tame.of_atoms
    repeat' first | constructor | exact fun _ _ => trivial
  have he (v : V) : (observe pre v).erase.eval.1.fst = v.fst := by
    change (observe (.pair (.atom .fst) _) v).erase.eval.1.fst = _
    rw [pair_result,atom_result]
    rfl
  change Clean w u d (observe (.fold k (.atom .oneNat) (.seq pre bodyMul)) x)
  rw [observe]
  apply Clean.delay
  rw [Journal.fold]
  apply Clean.next
  · exact Tame.of_atoms (c:=.atom .oneNat) (fun _ _ => trivial) x
  intro y
  apply Clean.down
  intro i z
  rw [observe]
  unfold Clean
  rw [events_bind]
  apply Segment.append (hp _)
  apply body_mul
  rw [he]
  exact h

theorem index_power {f : X → ℕ} (p : Build K f t) (k : ℕ)
    (h : Tame w u d (tree p.program)) (hb : ∀ x,
      (observe (tree p.program) x).erase.eval.1.natural ≤ max 1 u) :
    Tame w u d (tree (powC k p).program) := by
  intro x
  change Segment w u d
    (observe (.seq (tree p.program) (tree (powCode (K:=K) k).program)) x).events
  rw [observe,events_bind]
  exact Segment.append (h x) (power_code k _ (hb x))

theorem literal_power (i k : ℕ) (hi : i ≤ u) :
    Tame w u 0 (tree (powC k (natural (K:=K) (X:=X) i)).program) := by
  apply index_power _ _ (natural_factor i hi).tame
  intro x
  rw [nat_tree]
  exact hi.trans (le_max_right ..)

end WLMI.BodyHeight
