import GMP.Panels.CutAdvance

/-!
# A single calendar transition in date coordinates
-/

namespace GMP.Panels.Cuts

open GMP.Cost Dispatch Colors

variable {S : Type} {n lo hi : ℕ} {q : Directory S} {C : Catalog q n}
  {u : Mark n} {a : Domain S} {F : Forest} {f : Map n}
  {l : List ℕ} {s : Slots} {h : Clock} {d k : Date}

def Window (F : Forest) (l : List ℕ) (lo hi : ℕ) (s : Slots) (h : Clock) (d : Date) :=
  Calendar s lo hi h (ancestors F d l) (future F d.1 l)

theorem Window.update (w : Window F l lo hi s h d) (ord : Ordered F l)
    (ok : Ready C F f u a) (adv : Advance F l d k) :
    Recorded C F f (current lo hi k) s a u (ancestors F d l ++ later F d.1 k.1 l)
      (ancestors F k l) (future F k.1 l)
      (events q (stage F (current lo hi k) h s a)) (bank C u a + price F d l + 31) := by
  have cal : Calendar s (current lo hi k).1 (current lo hi k).2.1 h
      (ancestors F d l) (later F d.1 k.1 l ++ future F k.1 l) := by
    rw [← ord.remaining adv.1]
    exact w
  have all := ord.proper_future d.1
  rw [ord.remaining adv.1] at all
  rw [adv.stack ord,price,ord.remaining adv.1]
  exact cal.events ok (ord.proper_ancestors d) all (ord.chain d)
    (fun _ m => (mem_later.mp m).2) (fun _ m => (mem_future.mp m).2)

end GMP.Panels.Cuts
