import GeneralMatching.Alarm.Run

/-! 初期予約と遷移後の予約。いずれも必要な葉に接する辺だけを走査する。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section

def Supplied (n : ℕ) (F : Tree) (G : Network) (s : Paint)
    (y : ℕ → ℝ) (τ : ℝ) (a g : ℕ → ℝ) (t : Atlas) (p : Pool) :=
  ∃ f, Served n F G s y τ a g t p f ∧ Covered n F G s a f p.2.1

def Touches (G : Network) (S : Nodes) (l : List ℕ) :=
  OnEdges G.E l ∧ ∀ e ∈ G.E, e ∉ l → avoids G S e

def loadRoots (env : Engine) (p : Pool) (roots : List ℕ) : Pool :=
  (p.1,p.2.1,refresh env.1.1 env.2.1.2 env.2.2.1 p.1 p.2.2 roots)
def refill (env : Engine) (p : Pool) (roots l : List ℕ) :=
  process env (loadRoots env p roots) l

def blank : Pool := (.empty,.empty,.empty)

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}
variable {h h' : Cards} {r' : ℕ → ℕ} {tags : Tags}
variable {file : Files} {A : Reals} {z' : Pool} {env : Engine}

variable {roots : List ℕ} {p0 : Pool}
namespace EngineOK
variable (p : EngineOK n F G K s y τ a g r file t tags h A)
include p

theorem from_start (x : Catalog F.R id roots) (ls : Touches G (lit F s) l) :
    let w := refill (setup n file t tags h A) blank roots l
    Supplied n F G s y τ a g t w := by
  have b : Present n F G s a (fun _ => none) .empty := by
    refine ⟨Priority.empty _,?_,?_⟩
    · intro e _ v eq; rw [Trie.get_empty] at eq; contradiction
    · intros; contradiction
  have q := fresh n F.leaves (pin n t)
  apply (p.process ls.1 _).1
  refine ⟨_,⟨q,b,p.toPrepared.start q x⟩,?_⟩
  intro e he no
  have u := ls.2 e he no
  have b := G.bounds _ he
  rw [←p.design.leaves] at b
  exact neither (fun v => u.1 (mem_lit.mpr ⟨b.1,v⟩)) (fun v => u.2 (mem_lit.mpr ⟨b.2,v⟩))

theorem resume {L : Cycles} {t' : Atlas}
    (d : Design H G L) (old : Supplied n H G s' y' τ a' g' t' p0)
    (tr : Spread H s' F s S) (eq : steady S a' a)
    (table : ∀ f, Sync n H.leaves (pin n t') f p0.1 → Sync n F.leaves (pin n t) f b)
    (sm : ∀ i ∈ roots, i < 2^n)
    (keep : ∀ i < 2^n, i ∉ roots → Unchanged H s' y' g' F s y g i)
    (ls : Touches G S l) :
    let w := refill (setup n file t tags h A) (b,p0.2) roots l
    Supplied n F G s y τ a g t w ∧ volume n w.2.1 ≤ volume n p0.2.1 + l.length := by
  obtain ⟨f,served,c⟩ := old
  have q := table f served.sync
  apply p.process ls.1
  exact ⟨f,⟨q,served.present.transfer tr eq d,p.toPrepared.transfer q served.booked tr.leaves sm keep⟩,
    fun e he no => (c e he).transfer tr eq d he (ls.2 e he no)⟩

end EngineOK

theorem Supplied.advance (h : Supplied n F G s y τ a g t z') (δ : ℝ) :
    Supplied n F G s (Search.advance F s y δ) (τ+δ) a g t z' := by
  obtain ⟨f,x,k⟩ := h; exact ⟨f,⟨x.sync,x.present,x.booked.advance δ⟩,k⟩

end
end GM.Alarm

