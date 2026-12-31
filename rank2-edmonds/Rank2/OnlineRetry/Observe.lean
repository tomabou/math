import Rank2.OnlineRetry.Directory

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


variable {α : Type} {l r : Select A α}

@[macro_inline] def chooseLabel (u : Bool) (e : Unit → Marks l id c b)
    (f : Unit → Marks r id c b) : Marks (Flow.branch (.flag u) l r) id c (b+1) where
  run h y :=
    let z := if u then (e ()).run h y else (f ()).run h y
    ⟨z.val,z.work+32,z.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have he : ∀ (v : Run α), Names N c b h (if u then l else r) x v.val v →
        Names N c (b+1) h (Flow.branch (.flag u) l r) x v.val
          ⟨v.val,v.work+32,v.peak⟩ := by
      intro v hv
      obtain ⟨w,ht,hp⟩ := hv
      refine ⟨2+w,?_,(hp.charge (show 32 ≤ 16384 by decide)).extend ?_ (by omega)⟩
      · have ht' : Trace h (if ((Code.flag (A:=A) u).run h x).val then l else r) x
            w v.peak (.send v.val x) := ht
        simpa only [Code.run,Run.step,Nat.zero_max] using Trace.branch (.flag u) ht'
      exact Nat.add_le_add (Nat.mul_le_mul_left c (show w ≤ 2+w by omega)) le_rfl
    apply he
    split
    · exact (e ()).ok h hx
    exact (f ()).ok h hx
  same := by
    intro K _ _ h g y
    split
    · have ht := (e ()).same h g y
      exact ⟨ht.1,congrArg (·+32) ht.2⟩
    have ht := (f ()).same h g y
    exact ⟨ht.1,congrArg (·+32) ht.2⟩

abbrev Reading (m : ℕ) := Option (Secant.Choice m) × Bool

def ask (W : Support m) (y : J) (q r : Circuit.Reader A (Key m J T)) (a : Route m) :
    Select A (Reading m) :=
  (Flow.first (fun i => .flag (W i)) a.vertices).bind fun
  | some _ => .label (none,true)
  | none => .branch (.flag a.selected)
    ((Flow.first (Secant.check y q r) a.choices).bind fun z => .label (z,z.isSome))
    (.label (none,false))

theorem asked {i : Y.nodes} {a : Route m} (h : Listed Y i a)
    (W : Support m) (y : J) (q r : Circuit.Reader A (Key m J T)) :
    ask W y q r a = Retry.inspect Y.forest W y q r i := by
  rw [ask,h.vertices,h.selected,h.choices]
  rfl

variable {q r : Circuit.Reader A (Key m J T)}


@[noinline,nospecialize] def choicePlanEval (q₀ : Guard (Circuit.Reader A (Key m J T)))
    (r₀ : Guard (Circuit.Reader A (Key m J T))) (y : J) (l : UniformForest.Reader q₀.spec c t)
    (v : UniformForest.Reader r₀.spec c t) (ht : 8 ≤ t) (hc : 80 ≤ c) (a : Route m)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (seekFirst a.choices (OnlineSecant.test y l v ht) hc).run hh xx

@[noinline,nospecialize] def choicePlan (q₀ : Guard (Circuit.Reader A (Key m J T)))
    (r₀ : Guard (Circuit.Reader A (Key m J T))) (y : J) (l : UniformForest.Reader q₀.spec c t)
    (v : UniformForest.Reader r₀.spec c t) (ht : 8 ≤ t) (hc : 80 ≤ c) (a : Route m) :
    Marks (Flow.first (Secant.check y q₀.spec r₀.spec) a.choices) id c 1 where
  run hh xx := choicePlanEval q₀ r₀ y l v ht hc a hh xx
  ok := fun hh _ _ hrep => (seekFirst a.choices (OnlineSecant.test y l v ht) hc).ok hh hrep
  same := fun hh ll xx => (seekFirst a.choices (OnlineSecant.test y l v ht) hc).same hh ll xx

@[macro_inline] def choiceRun (y : J) (l : UniformForest.Reader q c t)
    (v : UniformForest.Reader r c t) (ht : 8 ≤ t) (hc : 80 ≤ c) (a : Route m) :
    Marks (Flow.first (Secant.check y q r) a.choices) id c 1 :=
  Guard.call (P:=fun q => (UniformForest.Reader q c t) → Marks (Flow.first (Secant.check y q r) a.choices) id c 1)
    (fun q₀ l => Guard.call (P:=fun r => (UniformForest.Reader r c t) → Marks (Flow.first (Secant.check y q₀.spec r) a.choices) id c 1)
    (fun r₀ v => choicePlan q₀ r₀ y l v ht hc a) r v) q l

@[macro_inline] def single (W : Support m) (y : J)
    (l : UniformForest.Reader q c t) (v : UniformForest.Reader r c t)
    (ht : 8 ≤ t) (hc : 80 ≤ c) (a : Route m) : Marks (ask W y q r a) id c 6 := by
  refine (seekFirst (A:=A) a.vertices (f:=fun i => .flag (W i))
    (fun i => EC.flag (W i) (by omega)) (c:=c) (by omega)).chain (b':=4) ?_
  intro u
  cases u with
  | some i => exact Marks.atom _ rfl (by decide)
  | none =>
    refine chooseLabel a.selected (b:=3) (fun _ => ?_) (fun _ => Marks.atom _ rfl (by decide))
    refine (choiceRun y l v ht hc a).chain (b':=1) ?_
    intro z
    exact Marks.atom _ rfl le_rfl

end Rank2.OnlineRetry

