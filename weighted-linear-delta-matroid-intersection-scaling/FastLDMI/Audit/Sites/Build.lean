import FastLDMI.Audit.Sites.Pair
import FastLDMI.Audit.Sites.Stitch

/-!
The balanced terminal-flag builder now consumes a descriptor instead of
the denotation of a zone. It passes that descriptor straight to the
recursive splitter. Its terminal case reads the supplied pair of rows.
Inside `StitchRows` the scalar loops charge each masked row and tag.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF
variable [DecidableEq K]

mutual
inductive BuildRows (ol : AxesOrder) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    Label V K → Engine V K → ℕ → Prop
  | single {A E t} : A.rows.length ≤ 2 → ReadTwo A E t →
      BuildRows ol h B k A E (inspect+t)
  | branch {A E P U m b t} : 2 < A.rows.length → FreshRows h B k A.rows P m →
      GrowRows ol h B k P U b → StitchRows ol B A.site U E t →
      BuildRows ol h B k A E (inspect+m+b+t)

inductive GrowRows (ol : AxesOrder) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List (Label V K) → List (Entry V K) → ℕ → Prop
  | nil : GrowRows ol h B k [] [] (steps [.read,.jump,.write])
  | cons {A E P U s t} : BuildRows ol h B k A E s → GrowRows ol h B k P U t →
      GrowRows ol h B k (A :: P) (⟨A.pivot,E⟩ :: U)
        (steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.write,.write,.write]+s+t)
end

variable [Fintype V] {A : Label V K} {P : List (Label V K)} {E : Engine V K}
    {U : List (Entry V K)} {ol : AxesOrder}

structure InFrame (d : Axis V) (h : V → V) (B : Matrix V V K) (A : Label V K) : Prop where
  ordered : Ready d A.rows
  clean : Clean h B A.site.zone
  active : A.site.Active h B

omit [DecidableEq K] in
theorem InFrame.mem (p : InFrame d h B A) : A.pivot ∈ A.rows :=
  List.mem_toFinset.mp p.active.mem

omit [DecidableEq K] in
theorem InFrame.len (p : InFrame d h B A) : A.rows.length = A.site.zone.card :=
  p.ordered.len

theorem InFrame.split (p : InFrame d h B A) (c : Fintype.card V ≤ 2^k)
    (q : FreshRows h B k A.rows P m) : ∀ X ∈ P, InFrame d h B X := by
  obtain ⟨u,v⟩ := q.exact p.ordered
  have t := (u.correct p.clean ((card_le_univ _).trans c)).1
  intro X w
  have i : X.site ∈ project P := List.mem_map_of_mem w
  exact ⟨v _ w,t.march.clean_site p.clean i,(t.march.member i).1⟩

theorem build_drop (c : Fintype.card V ≤ 2^k)
    (z : BuildRows ol h B k A E m) : InFrame d h B A →
    Build ol B (DNS.splitter d h B k) A.site E m := by
  refine BuildRows.rec
    (motive_1 := fun A E m _ => InFrame d h B A →
      Build ol B (DNS.splitter d h B k) A.site E m)
    (motive_2 := fun P U m _ => (∀ A ∈ P, InFrame d h B A) →
      Grow ol B (DNS.splitter d h B k) (project P) U m)
    ?_ ?_ ?_ ?_ z
  · intro A E t e r p
    exact .single (p.len ▸ e) ((readTwo_iff p.ordered p.mem).mp r)
  · intro A E P U m b t e w _ g ih p
    exact .branch (p.len ▸ e) (w.exact p.ordered).1 (ih (p.split c w)) (stitch_iff.mpr g)
  · intro _;exact .nil
  intro A E P U s t _ _ i j p
  exact .cons (i (p _ (.head _))) (j (fun _ b => p _ (.tail _ b)))

theorem build_pad {X : Site V K} (c : Fintype.card V ≤ 2^k)
    (z : Build ol B (DNS.splitter d h B k) X E m) :
    ∀ A, A.site = X → InFrame d h B A → BuildRows ol h B k A E m := by
  refine Build.rec
    (motive_1 := fun X E m _ => ∀ A : Label V K, A.site = X →
      InFrame d h B A → BuildRows ol h B k A E m)
    (motive_2 := fun P U m _ => ∀ L, project L = P → (∀ A ∈ L, InFrame d h B A) →
      GrowRows ol h B k L U m)
    ?_ ?_ ?_ ?_ z
  · rintro _ E t e r A rfl p
    exact .single (p.len.symm ▸ e) ((readTwo_iff p.ordered p.mem).mpr r)
  · rintro _ E P U m b t e w _ g ih A rfl p
    obtain ⟨L,y,rfl,_⟩ := (fresh_iff p.ordered).mp w
    exact .branch (p.len.symm ▸ e) y (ih _ rfl (p.split c y)) (stitch_iff.mp g)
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

theorem build_iff (c : Fintype.card V ≤ 2^k) (p : InFrame d h B A) :
    Build ol B (DNS.splitter d h B k) A.site E m ↔ BuildRows ol h B k A E m :=
  ⟨fun q => build_pad c q A rfl p, fun q => build_drop c q p⟩

end FastLDMI.Audit.Sites
