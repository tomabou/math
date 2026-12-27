import GeneralMatching.Alarm.BookCode

/-! 走査の入力と表の意味。二端点を同じ方法で扱い、両方が新たに外側になった場合は重複を許す。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section

abbrev Pool := Sheet × Diary × Diary
abbrev Engine := (ℕ × Files) × (Atlas × Tags) × Cards × Reals
abbrev Tip := ℕ × ℕ × Bool
abbrev Check := ℝ × Tip × Tip

def setup (n : ℕ) (file : Files) (t : Atlas) (tags : Tags) (h : Cards) (A : Reals) : Engine :=
  ((n,file),(t,tags),h,A)
def reading (n : ℕ) (t : Atlas) (h : Cards) (v : ℕ) : Tip :=
  let i := owner n t v
  (v,i,!(label n h i).1.isSome)
def observe (env : Engine) (w : Triple) : Check :=
  let n := env.1.1
  let a := Trie.price n env.2.2.2
  let tip := reading n env.2.1.1 env.2.2.1
  (w.2.2-a w.1-a w.2.1,tip w.1,tip w.2.1)
def inspect (env : Engine) (e : ℕ) := observe env (Search.load env.1.1 env.1.2 e)

def proposal (n : ℕ) (tags : Tags) (h : Cards) (p : Pool) (i : ℕ) (b : Sheet) : Pool :=
  (b,p.2.1,replace n tags h b p.2.2 i)
def bid (env : Engine) (p : Pool) (x : Tip) (c : Bid) :=
  proposal env.1.1 env.2.1.2 env.2.2.1 p x.2.1 (revise env.1.1 env.2.1.1 p.1 x.1 c)
def lock (n : ℕ) (p : Pool) (e : ℕ) (w : ℝ) : Pool :=
  (p.1,put n p.2.1 e (some (w/2,.inr e)),p.2.2)
def register (env : Engine) (p : Pool) (e : ℕ) (x : Check) : Pool :=
  if x.2.1.2.2 then
    if x.2.2.2.2 then lock env.1.1 p e x.1 else bid env p x.2.2 (x.1,e)
  else if x.2.2.2.2 then bid env p x.2.1 (x.1,e) else p
def insertEdge (env : Engine) (p : Pool) (e : ℕ) := register env p e (inspect env e)
def process (env : Engine) (p : Pool) (l : List ℕ) := l.foldl (insertEdge env) p

def source (F : Tree) (s : Paint) (v : ℕ) : Tip := (v,F.top v,decide (seen F s v))

structure EngineOK (n : ℕ) (F : Tree) (G : Network) (K : Cycles) (s : Paint)
    (y : ℕ → ℝ) (τ : ℝ) (a g : ℕ → ℝ) (r : ℕ → ℕ)
    (file : Files) (t : Atlas) (tags : Tags) (h : Cards) (A : Reals) : Prop
    extends Prepared n F s y τ g r t tags h where
  design : Design F G K
  small : Peel.Short n G.E
  data : Records n G file
  amount : ∀ v ∈ F.leaves, Trie.price n A v = a v

structure Served (n : ℕ) (F : Tree) (G : Network) (s : Paint)
    (y : ℕ → ℝ) (τ : ℝ) (a g : ℕ → ℝ) (t : Atlas) (p : Pool) (f : Priority.Values) : Prop where
  sync : Sync n F.leaves (pin n t) f p.1
  present : Present n F G s a f p.2.1
  booked : Booked n F s y τ g f p.2.2

def Pending (n : ℕ) (F : Tree) (G : Network) (s : Paint)
    (y : ℕ → ℝ) (τ : ℝ) (a g : ℕ → ℝ) (t : Atlas) (p : Pool) (l : List ℕ) :=
  ∃ f, Served n F G s y τ a g t p f ∧ ∀ e ∈ G.E, e ∉ l → Charged n F G s a f p.2.1 e

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}
variable {h h' : Cards} {r' : ℕ → ℕ} {tags : Tags}
variable {file : Files} {A : Reals} {z' : Pool} {env : Engine}

theorem Prepared.reading (p : Prepared n F s y τ g r t tags h) (hv : v ∈ F.leaves) :
    Alarm.reading n t h v = source F s v := by
  rw [Alarm.reading,p.stamp.owner p.sm hv]
  rw [p.card.color (Tree.index (F.leaves_sub hv))]
  simp [source,seen,Outer]
  rw [Bool.eq_iff_iff]; simp

theorem EngineOK.inspect (p : EngineOK n F G K s y τ a g r file t tags h A) (he : e ∈ G.E) :
    Alarm.inspect (setup n file t tags h A) e =
      (gap G a e,source F s (G.a e),source F s (G.b e)) := by
  have l := G.bounds _ he; rw [←p.design.leaves] at l
  simp only [Alarm.inspect,setup,p.data.read he,observe,info,p.amount _ l.1,p.amount _ l.2,
    p.toPrepared.reading l.1,p.toPrepared.reading l.2,gap]

end
end GM.Alarm

