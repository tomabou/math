import FastLDMI.Audit.Sites.Build
import FastLDMI.TS2.Flat.Api

/-!
The flat star solver has a separate terminal-flag constructor with
faster support recovery. It uses the same row lists and the same
scalar setup loops but its own last compilation command `Fetch.Weave`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF
variable [DecidableEq K]

inductive CaptureRows (ol : AxesOrder) (B : Matrix V V K) (A : Site V K)
    (U : List (Entry V K)) : Engine V K → ℕ → Prop
  | run {t p E b} :
      t = started U → p = setupRows t.result B A U →
      TS2.Fetch.Weave (ol t.result) p.result.1 p.result.2 U E b →
      CaptureRows ol B A U E (t.time+p.time+b)

omit [DecidableEq V] in
theorem capture_iff {ol : AxesOrder} {A : Site V K} {U : List (Entry V K)} {E : Engine V K} :
    TS2.Fetch.Capture ol B A U E m ↔ CaptureRows ol B A U E m := by
  constructor
  · intro z
    cases z with
    | compile x => exact .run (started_exact _).symm (setup_exact _ _ _ _).symm x
  intro z
  cases z with
  | @run t p E b q y x =>
    rw [started_exact] at q
    rw [setup_exact] at y
    subst t p
    exact .compile x

mutual
inductive HarvestRows (ol : AxesOrder) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    Label V K → Engine V K → ℕ → Prop
  | single {A E t} : A.rows.length ≤ 2 → ReadTwo A E t →
      HarvestRows ol h B k A E (inspect+t)
  | branch {A E P U m b t} : 2 < A.rows.length → FreshRows h B k A.rows P m →
      GatherRows ol h B k P U b → CaptureRows ol B A.site U E t →
      HarvestRows ol h B k A E (inspect+m+b+t)

inductive GatherRows (ol : AxesOrder) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List (Label V K) → List (Entry V K) → ℕ → Prop
  | nil : GatherRows ol h B k [] [] (steps [.read,.jump,.write])
  | cons {A E P U s t} : HarvestRows ol h B k A E s → GatherRows ol h B k P U t →
      GatherRows ol h B k (A :: P) (⟨A.pivot,E⟩ :: U)
        (steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.write,.write,.write]+s+t)
end

variable [Fintype V] {A : Label V K} {P : List (Label V K)} {E : Engine V K}
    {U : List (Entry V K)} {ol : AxesOrder}

theorem harvest_drop (c : Fintype.card V ≤ 2^k)
    (z : HarvestRows ol h B k A E m) : InFrame d h B A →
    TS2.Fetch.Plant ol B (DNS.splitter d h B k) A.site E m := by
  refine HarvestRows.rec
    (motive_1 := fun A E m _ => InFrame d h B A →
      TS2.Fetch.Plant ol B (DNS.splitter d h B k) A.site E m)
    (motive_2 := fun P U m _ => (∀ A ∈ P, InFrame d h B A) →
      TS2.Fetch.Germ ol B (DNS.splitter d h B k) (project P) U m)
    ?_ ?_ ?_ ?_ z
  · intro A E t e r p
    exact .single (p.len ▸ e) ((readTwo_iff p.ordered p.mem).mp r)
  · intro A E P U m b t e w _ g ih p
    exact .branch (p.len ▸ e) (w.exact p.ordered).1 (ih (p.split c w)) (capture_iff.mpr g)
  · intro _;exact .nil
  intro A E P U s t _ _ i j p
  exact .cons (i (p _ (.head _))) (j (fun _ b => p _ (.tail _ b)))

theorem harvest_pad {X : Site V K} (c : Fintype.card V ≤ 2^k)
    (z : TS2.Fetch.Plant ol B (DNS.splitter d h B k) X E m) :
    ∀ A, A.site = X → InFrame d h B A → HarvestRows ol h B k A E m := by
  refine TS2.Fetch.Plant.rec
    (motive_1 := fun X E m _ => ∀ A : Label V K, A.site = X →
      InFrame d h B A → HarvestRows ol h B k A E m)
    (motive_2 := fun P U m _ => ∀ L, project L = P → (∀ A ∈ L, InFrame d h B A) →
      GatherRows ol h B k L U m)
    ?_ ?_ ?_ ?_ z
  · rintro _ E t e r A rfl p
    exact .single (p.len.symm ▸ e) ((readTwo_iff p.ordered p.mem).mpr r)
  · rintro _ E P U m b t e w _ g ih A rfl p
    obtain ⟨L,y,rfl,_⟩ := (fresh_iff p.ordered).mp w
    exact .branch (p.len.symm ▸ e) y (ih _ rfl (p.split c y)) (capture_iff.mp g)
  · intro L e _
    obtain rfl : L = [] := by simpa [project] using e
    exact .nil
  intro X E P U s t _ _ i j L e p
  cases L with
  | nil => simp [project] at e
  | cons A L =>
    simp only [project,List.map_cons,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact .cons (i A rfl (p _ (.head _))) (j L rfl (fun _ b => p _ (.tail _ b)))

theorem harvest_iff (c : Fintype.card V ≤ 2^k) (p : InFrame d h B A) :
    TS2.Fetch.Plant ol B (DNS.splitter d h B k) A.site E m ↔ HarvestRows ol h B k A E m :=
  ⟨fun q => harvest_pad c q A rfl p, fun q => harvest_drop c q p⟩


theorem prepare_iff {J : TS2.Flat.Api V K}
    (c : Fintype.card V ≤ 2^k) (p : InFrame d h B A) :
    TS2.Flat.prepare d h B k A.site J m ↔ HarvestRows TF.standardOrder h B k A J.val m :=
  harvest_iff c p

end FastLDMI.Audit.Sites
