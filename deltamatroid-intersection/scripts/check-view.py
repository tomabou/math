#!/usr/bin/env python3
"""Optional offline cross-check of the browser example against direct determinants."""
from itertools import product
from math import inf
from pathlib import Path
import shutil
import sys

from playwright.sync_api import sync_playwright

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
sys.path.insert(0, str(EXAMPLES))
from triangle import mul, order, state_det  # noqa: E402


def verify(page):
    states = ["".join(state) for state in product("+-*", repeat=3)]
    # Exercise actual controls, collect the terms before squaring and read the trace.
    records = page.evaluate("""states => {
      const data = [];
      for (let a = 0; a < 7; a++) {
        const first = document.getElementById("first");
        first.value = a;
        first.dispatchEvent(new Event("change"));
        for (const button of document.querySelectorAll("[data-pair]")) {
          button.click();
          const [b,c] = Array.from(button.dataset.pair, Number);
          data.push({labels: [a,b,c], root: button.textContent,
            active: button.getAttribute("aria-pressed"),
            polys: states.map(s => pfaffian([a,b,c],s)),
            choices: Array.from(document.querySelectorAll("#steps tr"), row =>
              Array.from(row.cells, td => [td.textContent, td.classList.contains("pick")])),
            vertices: Array.from(document.querySelectorAll(".node.on"), g => Number(g.id[1])),
            total: document.getElementById("total").textContent});
        }
      }
      return data;
    }""", states)
    assert len(records) == 343
    assert {tuple(r["labels"]) for r in records} == set(product(range(7), repeat=3))
    for r in records:
        labels = r["labels"]
        assert r["active"] == "true"
        table = {s: state_det(labels, s) for s in states}
        for s, poly in zip(states, r["polys"], strict=True):
            assert mul(poly, poly) == table[s], (labels, s)
        state = "***"
        show = lambda x: "∞" if x == inf else str(x)
        assert r["root"] == show(order(table[state]))
        if not table[state]:
            assert r["vertices"] == [] and len(r["choices"][0]) == 1
            continue
        assert len(r["choices"]) == 3
        for i, row in enumerate(r["choices"]):
            yes, no = [state[:i] + m + state[i+1:] for m in "+-"]
            a, b = order(table[yes]), order(table[no])
            assert row[1] == [show(a), a <= b] and row[2] == [show(b), b < a], (labels, i)
            state = yes if a <= b else no
        chosen = [i+1 for i, m in enumerate(state) if m == "+"]
        assert r["vertices"] == chosen
        assert r["total"].endswith(str(sum((3, 2, 2)[i-1] for i in chosen)))
    print("343 control selections and traces checked. All 9,261 squared polynomials agree.")


def layout(page):
    for language in ("en", "ja"):
        if page.locator("html").get_attribute("lang") != language:
            page.locator("#language").click()
        for width in (320, 390, 768, 800, 1080, 1440):
            page.set_viewport_size({"width": width, "height": 840})
            for i, preset in enumerate(("111", "116", "016")):
                page.locator(f'[data-set="{preset}"]').click()
                assert page.locator("#labels").text_content() == "α = (" + ", ".join(preset) + ")"
                assert page.locator("#result").get_attribute("class") == ("good","cancel","zero")[i]
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
                assert page.evaluate("""() => [...document.querySelectorAll("button, td, th, #free")]
                       .every(n => n.scrollWidth <= n.clientWidth + 1)"""), (language, width, preset)
    print("English and Japanese controls checked at six widths.")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    errors = []
    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True, executable_path=shutil.which("chromium"))
        page = browser.new_page(offline=True, locale="en-US")
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.on("request", lambda r: errors.append(r.url))
        page.set_content((EXAMPLES / "triangle.html").read_text(encoding="utf-8"))
        page.locator("summary").click()
        verify(page)
        layout(page)
        assert not errors, errors
        browser.close()


if __name__ == "__main__":
    main()
