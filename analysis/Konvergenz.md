# Konvergenz der glatten Grenzkorrektur

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Analytisches Hilfsresultat.** Es ergänzt die Konstruktion aus [Waerme.md](Waerme.md) und benutzt dieselben Notationen. Die Aufstellung des Vergleichsproblems geht auf die dort genannten Beiträge zu Berrys Austausch und Popawalas homogenen Wegen zurück.

## 1. Aussage

Die in Waerme §2 stufenweise berechneten Polynome sind Taylorpolynome einer konvergenten Potenzreihe um $(X,Y,w)=(0,0,0)$. Es gibt somit in einer festen Umgebung analytische Funktionen der drei Parameter $P_\pm(v)$, $B=P_\pm(0)$ wie in Waerme §1. Die Flussbedingung und beide Differentialgleichungen aus Waerme (1) gelten dort **exakt**. Alle festen Parameterableitungen der $P_\pm$ samt jeder festen Zahl einseitiger Ableitungen in $v$ haben in einer kleineren festen Umgebung gleichmäßige Gaußschranken.

Insbesondere bleibt die glatte Rechnung aus Waerme gültig für $n/L$ unter einer genügend kleinen festen Konstante, mit entfallenden Fehlern $O_m(u^{m+1})$. Dies betrifft zunächst die glatte Rechnung. Die übrigen Fehler des diskreten Problems sind gesondert abzuschätzen.

## 2. Gleichmäßige Schranke für die eindimensionale Gleichung

Sei $k\ge0$ und $l=1+2k$. Wir nehmen auf den beiden Halbachsen die abfallende Lösung von

$$
 f''+vf'-lf=J,\qquad
 f(0+)=f(0-),\qquad f'(0+)-f'(0-)=j .
$$

Die Existenz und Eindeutigkeit für die hier vorkommenden rechten Seiten ergibt sich aus Waerme (4), (5). Wir schreiben

$$
 \|f\|_k=\sup_{v\in\mathbb R}
  e^{v^2/4}\left(
   (1+k)|f(v)|+\sqrt{1+k}\,|f'(v)|+|f''(v)|\right),
 \qquad |J|_*=\sup_v e^{v^2/4}|J(v)|.
$$

An null werden beide einseitigen Werte erfasst. Mit einer von $k$ unabhängigen Konstanten gilt

$$
                  \|f\|_k\le C(|J|_*+\sqrt{1+k}\,|j|).               \tag{1}
$$

Zum Beweis setze $g=e^{v^2/4}f$, $M=l+1/2$, $Q=M+v^2/4$. Dann gilt $g''-Qg=e^{v^2/4}J$ und derselbe Sprung der Ableitung. Falls $|J|_*<\infty$, wächst $g$ nach der Integraldarstellung Waerme (5) höchstens polynomial, mit hier noch von $k$ abhängigen Konstanten. Tatsächlich ist die abfallende homogene Lösung durch ein Polynom mal $e^{-v^2/2}$ beschränkt, die wachsende Lösung polynomial und die inverse Wronski-Determinante ein Vielfaches von $e^{v^2/2}$. Beim ersten Integral verbleibt im Integranden ein Polynom mal $e^{-t^2/4}$, beim zweiten höchstens ein Polynom mal $e^{t^2/4}$.

Für den Operator $-\partial_v^2+Q$ hat $9/Q$ Bild mindestens eins. Denn

$$
 (1/Q)''=-1/(2Q^2)+v^2/(2Q^3)\le2/Q^2\le 8/9 .
$$

Die Funktion $e^{-\sqrt M |v|}/(2\sqrt M)$ hat auf den offenen Halbachsen nichtnegatives Bild und Sprung $-1$ der Ableitung. Also gilt

$$
 |g(v)|\le 9|J|_*/Q(v)+ |j|\,e^{-\sqrt M |v|}/(2\sqrt M).             \tag{2}
$$

Dazu vergleiche die rechte Seite mit $g$ und $-g$ und addiere zunächst noch $\varepsilon\cosh(v)$ zur rechten Seite. Ihr Bild ist dann strikt größer als die Bilder beider Funktionen, und sie überwiegt im Unendlichen. Ein negatives Minimum ihrer Differenz ist im Innern ausgeschlossen. Bei null wäre dafür ein nichtnegativer Sprung der Ableitung nötig. Dieser ist nach Konstruktion höchstens null. Bei Sprung null wäre die Ableitung null und die einseitige zweite Ableitung strikt negativ, ebenfalls unmöglich. Danach lasse $\varepsilon$ gegen null gehen.

Aus (2) und der Gleichung sind $Q|g|$ und $|g''|$ durch $C(|J|_*+\sqrt M |j|)$ beschränkt. Für $g'$ nehme einen Differenzenquotienten der Länge $1/\sqrt{Q(v)}$ in Richtung größerer $|v|$ und schätze den Rest durch die zweite Ableitung ab. Das liefert dieselbe Schranke für $\sqrt Q |g'|$. Die Rückkehr zu $f$ beweist (1).

## 3. Gemeinsame Majorante aller Grade

Für einen Multiindex $I=(i,j,k)$ mit $i+j+k=d$ bezeichne $P_I$ den Koeffizienten von $X^iY^j w^k$ der beiden Halbseiten von $P$. Setze

$$
 N_I=\frac{d!}{i!j!k!},\qquad
 A_d=\max_{|I|=d}\frac{\omega^k}{N_I}\|P_I\|_k ,
$$

mit einem noch festzulegenden kleinen $\omega>0$. Es ist $A_0=0$. Für Produkte verwenden wir

$$
         \sum_{\substack{I_1+I_2=I\\ |I_1|=r}}
                 N_{I_1}N_{I_2}=N_I .                               \tag{3}
$$

Dies folgt durch Multiplikation der multinomialen Entwicklungen der Potenzen $r$ und $d-r$ von $X+Y+w$. Insbesondere ergeben sich bei Produkten die gewöhnlichen Faltungssummen der Majoranten.

Wir gehen die rechte Seite von Waerme (3) durch. Der Term $-2w\partial_x P$ auf der positiven Halbachse liefert für $k\ge1$ die einfache Abschätzung

$$
 \frac{\omega^k}{N_I}\,(i+1)|P_{i+1,j,k-1}|_*
 \le \omega\,\frac{(i+1)N_{i+1,j,k-1}}{k N_I} A_d
 =\omega A_d .                                                       \tag{4}
$$

Hier wurde der Faktor $k$ in der Norm für $k-1$ benutzt. Genauso behandelt man $-2w\partial_y P$ auf der negativen Seite. Für $k=0$ fehlen diese Terme. Das sind die einzigen Beiträge aus demselben Gesamtgrad auf der rechten Seite.

Die reinen Parameterfunktionen $c_+^2=(1+X)^{-2}$ und $c_-^2=(1+Y)^{-2}$ haben ohne ihr konstantes Glied in jedem Grad $r\ge1$ Majorante $D_r=r+1$. Da $|P_I''|_*\le\|P_I\|_k$, hat $(1-c_\pm^2)P''$ nach (3) Majorante $\sum_{r=1}^{d-1}D_r A_{d-r}$ im Grad $d$.

Der Koeffizient $B_I=P_I(0)$ hat Betrag höchstens $\|P_I\|_k/(1+k)$. Daher haben $B$, $w B_w$ und $w B_{x_\pm}$ jeweils Majorante höchstens $A_d$, für das letzte Glied sogar $\omega A_d$ nach (4). Das Produkt $\{B+2w(B_w-B_{x_\pm})\}P'$ hat also für $\omega\le1$ Majorante höchstens $5\sum_{r=1}^{d-1}A_r A_{d-r}$.

Zuletzt wird der Sprung von $P'$ durch die Flussbedingung aus Waerme (1) bestimmt. Die rechte Seite für diesen Sprung ist

$$
       -(c_+^2-c_-^2)-(c_+^2-1)P_+'(0)+(c_-^2-1)P_-'(0).
$$

Das erste Glied hat nur $k=0$. In den Produkten tragen die Vorfaktoren keine Potenz von $w$. Der zusätzliche Faktor $\sqrt{1+k}$ in (1) wird daher jederzeit durch denselben Faktor für die Steigung im betreffenden $P_I$ absorbiert. Die Majorante für den gewichteten Sprung ist höchstens $2D_d+2\sum_{r=1}^{d-1}D_r A_{d-r}$.

Nach (1) und (4) ist somit, mit fester Konstante $C_1$ unabhängig von $d,\omega$,

$$
    A_d\le C_1\left(
            \omega A_d+D_d+
         \sum_{r=1}^{d-1}(D_r A_{d-r}+A_r A_{d-r})\right).
$$

Wähle $\omega$ so klein, dass das erste Glied rechts absorbiert wird. Die Potenzreihe der $A_d$ wird dann koeffizientenweise majorisiert durch die um null verschwindende analytische Lösung von

$$
   J(z)=2C_1\big(D(z)+D(z)J(z)+J(z)^2\big),
               \qquad D(z)=(1-z)^{-2}-1 .
$$

Das folgt direkt aus der Rekursion und der quadratischen Lösungsformel mit Wurzelzweig eins bei null. Alle Koeffizienten sind nichtnegativ. Insbesondere konvergiert $\sum_{d\ge1} A_d r^d$ für ein $r>0$.

## 4. Folgerung

Wegen der Definition von $N_I$ konvergiert die Reihe für $P$ samt der in der Norm kontrollierten Ableitungen absolut und mit den Gaußgewichten, sobald $|X|+|Y|+|w|/\omega<r$. In kleineren Gebieten folgt dies auch für jede feste Anzahl von Parameterableitungen. Dadurch gelten die Koeffizientengleichungen von Waerme (1) bis (3) als echte Gleichungen mit Rest null. Höhere Ableitungen in $v$ folgen auf jeder Halbseite durch wiederholtes Ableiten der nun gültigen Differentialgleichung nach Auflösung nach $P''$. Jeder weitere Schritt bringt höchstens feste Polynomfaktoren in $v$ sowie Parameterableitungen zuvor behandelter Ordnungen. Sie werden bei Verkleinerung der Gaußkonstante absorbiert.

Durch die Antisymmetrie der einzelnen Koeffizienten gilt wieder $B=(y-x)b(x,y,w)$ mit analytischem $b$, $b(1,1,0)=\sqrt{2/\pi}$. Bei einem Schritt ändern sich $x,y,w$ um höchstens $1/L$. Die Änderung von $\sqrt H B$ beträgt deshalb höchstens $C(u/\sqrt H+\sqrt H/L)\le C'u/\sqrt H$, da $H\le n+1$. $\square$
