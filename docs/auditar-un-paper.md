[← Guía de ScienceLean](README.md)

# Auditar un paper sin escribir Lean

Empezá con una afirmación que se pueda comprobar. «¿Dos de tres resultados cumplen el umbral?» tiene una respuesta calculable. «¿Está bien hecho el estudio?» requiere revisar muchas otras cuestiones.

## 1. Leer una tabla de prueba

Este es el archivo completo [Control.sci](../examples/audit/Control.sci):

```text
science Independent where
significance_threshold 0.01
table Battery
p testA 0.01 significant
p testB 0.008
p testC 0.5
claim majority
```

- `significance_threshold 0.01` fija el criterio: **p ≤ 0,01**. En el archivo se usa punto decimal.
- `significant` registra una marca del autor. No obliga al programa a contar esa fila ni excluye las filas sin marca.
- `claim majority` pide comprobar si **más de la mitad** cumple el criterio.

Desde la raíz del repositorio, con Lean 4.10.0 y `sh`:

```sh
sh science.sh audit --exact examples/audit/Control.sci
```

```text
Battery: significant 2/3; claimed majority; consistent
Lean: 4 exact checks verified; no numerical estimates requested.
```

`testA` cuenta porque está justo en el umbral. `testB` también cuenta, aunque no tenga la marca. `testC` no. **Dos de tres son mayoría.** Las cuatro comprobaciones de Lean son verificaciones matemáticas, no cuatro observaciones.

## 2. Leer el caso Bustabad

La [transcripción del trabajo de Karem Bustabad Anca](../examples/audit/Bustabad.sci) reúne tres tablas. Para leer el resultado sin ejecutar nada, seguí con el resumen. Para reproducirlo:

```sh
sh science.sh audit --series examples/audit/Bustabad.sci
```

| Tabla | Qué se contrasta | Qué muestra el informe |
|---|---|---|
| 3 | Se afirman 4 modelos significativos de 5. | Cumplen 3. El modelo aditivo está marcado como significativo, pero su p es 0,093 y el umbral es 0,05. |
| 4 | Se afirma que hay mayoría. | Cumplen 2 de 5. Harían falta al menos 3. |
| 6 | Los 7 valores p publicados cumplen el umbral. ¿Se obtiene lo mismo con los estadísticos y grados de libertad impresos? | Solo 3 cumplen al recalcular. Las 4 interacciones quedan por encima del umbral. |

### Por qué una fila da conflicto

```text
wald TA_PvuII 5.093 df 2 p 0.024 significant
```

La fila informa un estadístico de Wald de 5,093, dos grados de libertad (`df`) y un valor p de 0,024. El programa compara ese p con el que corresponde al estadístico bajo el contraste chi-cuadrado indicado.

| Fragmento de la salida | Cómo leerlo |
|---|---|
| `point p=[0.078355,0.078356]` | Si 5,093 es exacto, el p calculado está entre esos extremos. |
| `band p=[0.077874,0.078836]` | Si 5,093 fue redondeado, el intervalo se amplía. No es un intervalo de confianza. |
| `threshold conflict` | El p publicado está por debajo de 0,05 y toda la banda calculada está por encima. |
| `printed p disjoint` | Aun admitiendo el redondeo de ambas cifras, los intervalos no se tocan. |

Son dos preguntas distintas. Dos valores p pueden estar del mismo lado del umbral y aun así ser incompatibles. `overlaps` significa que no se descartó la coincidencia. `unresolved` significa que la precisión disponible no permite decidir el lado del umbral.

**Qué pedir al autor:** la salida original del modelo para verificar el estadístico, los grados de libertad y el p de cada fila. La [variante sintética](../examples/audit/Alternative.sci) cambia varias premisas, entre ellas los grados de libertad. Sirve como control, no como corrección del trabajo.

## 3. Elegir el comando

| Comando | Cuándo usarlo |
|---|---|
| `audit --exact` | Para recuentos o comparaciones sin estimaciones decimales de p. En Wald sigue usando una tabla externa de cortes para α = 0,05. |
| `audit --series` | Para recalcular Wald sin tabla externa. Admite de 1 a 10 grados de libertad y una banda del estadístico dentro de [0, 40], recortada a cero por abajo. |
| `audit` | Para el informe con cortes y diagnósticos numéricos aproximados. Esas estimaciones no están certificadas. |
| `prove --series` | Para guardar la evidencia matemática en un archivo, en vez de mostrar el informe. |

Los atajos de la tabla van después de `sh science.sh` y antes de la ruta del `.sci`. Para exportar y verificar por separado desde la raíz del repositorio, asegurate primero de que no exista `Evidencia.lean` para no sobrescribirlo:

```sh
sh science.sh prove --series examples/audit/Bustabad.sci > Evidencia.lean
LEAN_PATH= lean Evidencia.lean
```

El certificado autónomo comprueba las cotas racionales. La [prueba de que esas cotas contienen el valor de la integral](../CHISQUARE.md) se verifica aparte con mathlib. No necesitás instalar mathlib para correr `audit`.

## 4. Preparar tu propio caso

1. Copiá [Control.sci](../examples/audit/Control.sci) y reemplazá el umbral, las filas y la afirmación. Guardá la página y la tabla de origen junto a la transcripción.
2. Conservá los ceros finales: `0.05` y `0.050` son el mismo número, pero expresan distinta precisión. No mezcles filas `p` y `wald` en una tabla.
3. Revisá el archivo contra el original antes de interpretar cualquier conflicto. Si cambiás un supuesto, guardá la variante por separado.

Un informe con `conflict` y comprobaciones verificadas **no es un error de ejecución**: Lean comprobó la discrepancia bajo las premisas escritas. No comprobó que el documento completo sea falso.

[Volver a la guía](README.md) · [Sintaxis completa](../Language.md#paper-audits-reported-significance-and-wald-decisions) · [Qué está demostrado](../FORMAL.md)
