"""Regenerate the two schedule tables and the vector diagram for the paper."""

from math import atan2, cos, sin
from pathlib import Path
from subprocess import check_output

from reportlab.pdfbase import pdfmetrics
from reportlab.pdfgen.canvas import Canvas


HERE = Path(__file__).resolve().parent
AUTHOR = "GPT-6.3 ASTRA"


def make_figure():
    def texfile(name):
        return check_output(["kpsewhich", name], text=True).strip()

    face = pdfmetrics.EmbeddedType1Face(texfile("qplr.afm"), texfile("qplr.pfb"))
    pdfmetrics.registerTypeFace(face)
    pdfmetrics.registerFont(pdfmetrics.Font("Pagella", face.name, "WinAnsiEncoding"))
    canvas = Canvas(str(HERE / "cycle.pdf"), pagesize=(412, 82), invariant=1,
                    initialFontName="Pagella")
    canvas.setAuthor(AUTHOR)
    canvas.setTitle("The first cycle on boards 1 and 2")
    canvas.setFillGray(0)
    canvas.setStrokeGray(0)
    canvas.setLineWidth(0.73)
    canvas.setLineCap(1)

    def head(x, y, angle):
        tip = canvas.beginPath()
        tip.moveTo(x, y)
        for t in (angle - 0.37, angle + 0.37):
            tip.lineTo(x - 4.8*cos(t), y - 4.8*sin(t))
        tip.close()
        canvas.drawPath(tip, stroke=0, fill=1)

    def arrow(x, y, u, v):
        t = atan2(v-y, u-x)
        x, y = x + 8*cos(t), y + 8*sin(t)
        u, v = u - 8*cos(t), v - 8*sin(t)
        canvas.line(x, y, u - 1.5*cos(t), v - 1.5*sin(t))
        head(u, v, t)

    def col(i):
        return 61 + 34*i

    for y, label in [(47, "Board 1"), (12, "Board 2")]:
        canvas.setFont("Pagella", 10)
        canvas.drawString(1, y-3.3, label)
        canvas.setFont("Pagella", 11)
        for i in range(11):
            canvas.drawCentredString(col(i), y-3.5, str(i))
    for i in (1, 3, 5, 7, 9):
        arrow(col(i), 12, col(i+1), 12)
    for i in (2, 4, 6, 8):
        arrow(col(i), 47, col(i+1), 47)
    arrow(col(0), 12, col(1), 47)
    p = canvas.beginPath()
    p.moveTo(col(10), 55)
    p.curveTo(col(10), 71, col(10)-15, 73, col(10)-29, 73)
    p.lineTo(col(0)+29, 73)
    p.curveTo(col(0)+15, 73, col(0), 71, col(0), 57)
    canvas.drawPath(p)
    head(col(0), 55, -atan2(1, 0))
    canvas.showPage()
    canvas.save()


def make_tables():
    lines = (HERE.parent / "Computational Proof" / "Submission.txt").read_text(encoding="ascii").splitlines()
    assert len(lines) == 349

    def pairs(r, same, other, games):
        return " ".join(w[0]+b[0] for turn, w, b in games
                        if (int(turn), int(w[2:]), int(b[2:])) == (r, same, other))

    def save(n, rows):
        content = "\n".join(rows) + "\n"
        (HERE / f"draw{n}.tex").write_text(content, encoding="ascii")

    odd = [line.split(",") for line in lines[3:168]]
    rows = []
    for b in range(1, 11, 2):
        if b > 1:
            rows.append(r"\addlinespace[3pt]")
        for r in (1, 2, 3):
            left = pairs(r, b, b, odd)
            floating = pairs(r, b+1, b, odd)
            right = pairs(r, b+1, b+1, odd)
            assert list(map(len, (left, floating, right))) == [14, 2, 14]
            label = f"{b}, {b+1}" if r == 1 else ""
            rows.append(f"{label} & {r} & {left} & {floating} & {right}" + r" \\")
    save(11, rows)
    even = [line.split(",") for line in lines[169:]]
    rows = []
    for b in range(1, 11):
        if b in (3, 5, 7, 9):
            rows.append(r"\addlinespace[3pt]")
        games = [pairs(r, b, b, even) for r in (1, 2, 3)]
        assert all(len(group) == 17 for group in games)
        rows.append(f"{b} & " + " & ".join(games) + r" \\")
    save(12, rows)


if __name__ == "__main__":
    make_figure()
    make_tables()
